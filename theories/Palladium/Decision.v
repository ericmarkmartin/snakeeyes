From Stdlib Require Import ZArith.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Language Lockstep.

(* A finite prefix of boolean tests. Each leaf is ordinary Palladium
   code, so all existing instruction and handler rules remain usable.
   The runtime gives meaning to the labels. No proof, closure or
   concrete representation of a boolean occurs in the program. *)
Inductive decision (Label F : Type) :=
  | ThenRun (body : code F)
  | IfObject (test : Label) (source : nat) (yes no : decision Label F).
Arguments ThenRun {Label F} _.
Arguments IfObject {Label F} _ _ _ _.

Inductive decision_process (Id Label F : Type) :=
  | Deciding (xs : list Id) (zs : list Z) (test : Label) (source : nat)
      (yes no : decision Label F)
  | Executing (p : process Id F).
Arguments Deciding {Id Label F} _ _ _ _ _ _.
Arguments Executing {Id Label F} _.

Definition enter {Id Label F} (xs : list Id) zs (tree : decision Label F) :=
  match tree with
  | ThenRun body => Executing (InFrame xs zs body)
  | IfObject test i yes no => Deciding xs zs test i yes no
  end.

Definition decided {Id Label F} (xs : list Id) zs (yes no : decision Label F)
    (r : api_result bool Id) :=
  match r with
  | Returned b => enter xs zs (if b then yes else no)
  | Raised e => Executing (Finished (Raised e))
  end.

Definition decision_value {Id Label F} (out : outcome Id) : decision_process Id Label F :=
  Executing (Finished out).
Definition decision_finished {Id Label F} (p : decision_process Id Label F) :=
  match p with Executing body => finished body | _ => None end.

Section Machine.
  Context {W Id Slot Label F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Local Notation term := (decision_process Id Label F).
  Local Notation state := (machine_state W Id).

  (* An invocation can change the world and raise. The next test
     obtains its route from the post-invocation world. A failed
     invocation bypasses both branches with its exception pending. *)
  Inductive decision_step : term -> state -> term -> state -> Prop :=
    | AskStep xs zs test i yes no x w r after :
        xs !! i = Some x -> ask test x w r after ->
        decision_step (Deciding xs zs test i yes no) (w,None)
          (decided xs zs yes no r) (after,pending r)
    | ContinueStep p σ q τ :
        transition m p σ q τ ->
        decision_step (Executing p) σ (Executing q) τ.

  Lemma decision_laws : LanguageMixin decision_value decision_finished (quiet decision_step).
  Proof.
    constructor; first done.
    - intros [|p] v Hval; first done. destruct p; try done. by injection Hval as ->.
    - intros p σ κ q τ forks (_ & _ & Hstep). destruct Hstep; first done.
      by destruct H.
  Qed.

  Definition decision_sequence := Sequential decision_value decision_finished
    decision_step decision_laws.
  Definition decision_machine := sequential_language decision_sequence.

  Lemma executing_step p σ q τ :
    decision_step (Executing p) σ q τ <->
      ∃ next, q = Executing next ∧ transition m p σ next τ.
  Proof.
    split; last by intros (? & -> & Hstep); constructor.
    intros Hstep. inversion Hstep; subst. by eexists.
  Qed.

  Lemma deciding_step xs zs test i yes no x w q τ :
    xs !! i = Some x ->
    (decision_step (Deciding xs zs test i yes no) (w,None) q τ <->
      ∃ r after, ask test x w r after ∧ q = decided xs zs yes no r ∧ τ = (after,pending r)).
  Proof.
    intros Hi. split.
    - intros Hstep. inversion Hstep; subst.
      lazymatch goal with
      | Harg : xs !! i = Some ?y, Hcall : ask test ?y _ _ _ |- _ =>
        rewrite Hi in Harg; injection Harg as <-; by do 2 eexists
      end.
    - intros (r & after & Ha & -> & ->). by eapply AskStep.
  Qed.
End Machine.
