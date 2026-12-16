From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Decision DecisionTrace DecisionObject
  ReturnObject ReturnTrace.

(* Select one of two existing locals by testing a third. Either
   candidate may be the tested local and the two may alias. Only
   the tested local is queried. The result is an object identity. *)
Definition select_local {Label F} test i yes no : decision Label (result_call F) :=
  IfObject test i (ThenRun (ReturnObject yes)) (ThenRun (ReturnObject no)).

Definition selected {Id} (y n : Id) (r : api_result bool Id) : api_result Id Id :=
  match r with
  | Returned b => Returned (if b then y else n)
  | Raised e => Raised e
  end.

Definition select_steps {Id} (r : api_result bool Id) :=
  match r with Returned _ => 3 | Raised _ => 1 end.

(* Both operands are locals. Short-circuiting here concerns truth
   dispatch and which reference escapes. Operand evaluation is separate. *)
Inductive connect := AndThen | OrElse.

Definition operands {A} (how : connect) (x y : A) :=
  match how with AndThen => (y,x) | OrElse => (x,y) end.
Definition short_circuit {Label F} how test : decision Label (result_call F) :=
  select_local test 1 (operands how 1 0).1 (operands how 1 0).2.
Definition operand_result {Id} how (x y : Id) :=
  selected (operands how x y).1 (operands how x y).2.

Section Steps.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Local Notation active := (return_model m).
  Local Notation query := (result_query ask).

  Definition selected_run xs tree w k (out : api_result Id Id) after :=
    decision_run active query (enter xs [] tree) ((w,None),None) k (result_status out)
      ((after,result_channel out),pending_error out).

  Theorem select_local_exact xs test i yes no x y n w k out after :
    xs !! i = Some x -> xs !! yes = Some y -> xs !! no = Some n ->
    (selected_run xs (select_local test i yes no) w k out after <->
      ∃ r, ask test x w r after ∧ k = select_steps r ∧ out = selected y n r).
  Proof.
    intros Hi Hy Hn. rewrite /selected_run /select_local /=
      (test_run active query xs [] test i x _ _ _ _ _ _ Hi).
    split.
    - intros (r & [mid channel] & steps & -> & (_ & Ha & Hch) & Hrun).
      simpl in Hch. subst channel. destruct r as [[|]|e]; apply body_run in Hrun.
      + apply (publish_steps m xs yes y mid steps out after Hy) in Hrun as (-> & -> & ->).
        by exists (Returned true).
      + apply (publish_steps m xs no n mid steps out after Hn) in Hrun as (-> & -> & ->).
        by exists (Returned false).
      + apply (stopped_error m e mid steps out after) in Hrun as (-> & -> & ->).
        by exists (Raised e).
    - intros (r & Ha & -> & ->). destruct r as [[|]|e].
      + exists (Returned true), (after,None), 2. split; first done. split; first by repeat split.
        apply body_run. by apply return_object_steps.
      + exists (Returned false), (after,None), 2. split; first done. split; first by repeat split.
        apply body_run. by apply return_object_steps.
      + exists (Raised e), (after,None), 0. split; first done. split; first by repeat split.
        apply body_run. constructor.
  Qed.

  Corollary short_circuit_exact how test x y w k out after :
    selected_run [y;x] (short_circuit how test) w k out after <->
      ∃ r, ask test x w r after ∧ k = select_steps r ∧ out = operand_result how x y r.
  Proof.
    destruct how; [apply (select_local_exact _ _ _ _ _ x y x)|
      apply (select_local_exact _ _ _ _ _ x x y)]; done.
  Qed.
End Steps.
