From Stdlib Require Import Bool ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  StatementSlots Statements StatementCheck StatementRaise StatementAssign CatchDecision
  NestedCatch NestedCatchRuns StoredLocals StoredBlock StoredRelease StoredExecution StoredForward Block.

Definition fresh_width (place : LocalStore.site) n :=
  match place with LocalStore.Save None => S n | _ => n end.

(* A prediction about one RHS. The summary only describes successful
   execution. A separate proof relates its state to the next world. *)
Definition rhs_prediction (Q Id : Type) :=
  Q -> list Id -> list instruction -> Forwarding.answer (datum Id * Q).

Definition predicts {Q A W} (rel : Q -> W -> Prop)
    (ans : Forwarding.answer (A * Q)) (x : A) (w : W) :=
  match ans with
  | Forwarding.Known (y,state) => x = y ∧ rel state w
  | Forwarding.Impossible => False
  | Forwarding.Unknown => True
  end.

Section Pass.
  Context `{Countable Id}.
  Variable pins : list Id.
  Context {Q : Type}.
  Variable probe : rhs_prediction Q Id.
  Definition in_pins (xs : list Id) := bool_decide (Forall (λ x, x ∈ pins) xs).

  Lemma in_pins_correct xs : in_pins xs = true <-> covered_by pins xs.
  Proof. by rewrite /in_pins bool_decide_eq_true Forall_forall. Qed.

  (* Each fresh slot extends the prefix to release on either exit.
     Check it before the RHS because a failed call can return with
     no new writes. The final expression needs no alias prediction. *)
  Fixpoint scan_pass (code : Suite.code) xs width q :=
    in_pins (take width xs) &&
    match code with
    | Suite.Leaf (Stmt.Finish _) => true
    | Suite.Evaluate ops place rest =>
        match probe q xs ops with
        | Forwarding.Impossible => true
        | Forwarding.Known (ObjectValue v,next) =>
            let update := LocalStore.update place v xs in
            in_pins update.2 && scan_pass rest update.1 (fresh_width place width) next
        | _ => false
        end
    | _ => false
    end.

  Lemma pass_prefix code xs n q :
    scan_pass code xs n q = true -> covered_by pins (take n xs).
  Proof.
    destruct code; cbn [scan_pass]; rewrite andb_true_iff;
      intros [Hpre _]; by apply in_pins_correct.
  Qed.

  Lemma leave_covered place (out : local_result Id Id Id) n :
    covered_by pins (take (fresh_width place n) out.1) ->
    covered_by pins (local_drops place out) ∧
    covered_by pins (take n (LocalStore.leave place out).1).
  Proof.
    destruct place as [|[i|]].
    - intros Hprefix. split; last done. intros x. by rewrite elem_of_nil.
    - intros Hprefix. split; last done. intros x. by rewrite elem_of_nil.
    - destruct out as [[|x xs] r].
      + intros Hprefix. split; first done. intros y. by rewrite take_nil elem_of_nil.
      + change (covered_by pins (x :: take n xs) ->
          covered_by pins [x] ∧ covered_by pins (take n xs)).
        intros Hall. split.
        * intros y Hy. rewrite elem_of_cons elem_of_nil in Hy.
          apply Hall. by rewrite elem_of_cons; naive_solver.
        * intros y Hy. apply Hall. by right.
  Qed.

  Context `{EqDecision Name} {W Slot : Type}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable omit : list Name.
  Variable stmt : Expr.statement Name.
  Variable table : pools Id.
  Variable rel : Q -> W -> Prop.
  Hypothesis Hvalid : ∀ (names : list Name) xs rhs ops w v u q,
    rel q w -> length xs = length names ->
    object_code table names (Expr.Return rhs) = Some ops ->
    statement_expression (api s) table names (Expr.Return rhs) xs w (Returned v) u ->
    predicts rel (probe q xs ops) (ObjectValue v) u.

  Lemma pass_assignment ops place rest xs n q v u :
    scan_pass (Suite.Evaluate ops place rest) xs n q = true ->
    predicts rel (probe q xs ops) (ObjectValue v) u ->
    let update := LocalStore.update place v xs in
    covered_by pins update.2 ∧
      ∃ next, rel next u ∧ scan_pass rest update.1 (fresh_width place n) next = true.
  Proof.
    cbn [scan_pass]. rewrite andb_true_iff.
    destruct (probe q xs ops) as [[[y|z] next]| |]; cbn [predicts].
    - intros [_ Hscan] [[= ->] Hrel]. rewrite andb_true_iff in_pins_correct in Hscan.
      split; first by apply Hscan. exists next. by split; last apply Hscan.
    - by intros [_ Hscan].
    - by intros _ Hfalse.
    - by intros [_ Hscan].
  Qed.

  Local Notation packed names bs := (store_bindings omit names bs stmt).
  Local Notation body names bs :=
    (suite_effect api model table missing policy s names (packed names bs)).

  Theorem pass_covered names bs xs code n w q :
    length xs = length names -> check_suite table names (packed names bs) = Some code ->
    rel q w -> scan_pass code xs n q = true ->
    stores_covered api model table missing policy s stmt omit pins names bs xs w ∧
    (∀ out t, body names bs xs w out t -> covered_by pins (take n out.1)).
  Proof.
    induction bs as [|[name rhs] rest IH] in names,xs,code,n,w,q |- *;
      intros Hlen Hcode Hrel Hscan;
      have Hprefix := pass_prefix _ _ _ _ Hscan.
    - split; first done. by intros out t [-> _].
    - apply checked_eval in Hcode as (ops & tail & -> & Hrhs & Htail).
      pose (target := slot_for omit names name).
      pose (place := LocalStore.locate target names).
      have Hstep v u (Hv : statement_expression (api s) table names (Expr.Return rhs)
          xs w (Returned v) u) :=
        pass_assignment ops place tail xs n q v u Hscan (Hvalid _ _ _ _ _ _ _ _ Hrel Hlen Hrhs Hv).
      have Hrecur v u next :=
        IH _ _ tail (fresh_width place n) u next (LocalStore.length_after target names v _ Hlen) Htail.
      split.
      + intros v u Hv. destruct (Hstep v u Hv) as [Hd (state & Hu & Hpass)].
        split; first done. destruct (Hrecur v u state Hu Hpass) as [Hr Hcovered]. split; first done.
        intros out t Hrun. exact (proj1 (leave_covered place out n (Hcovered _ _ Hrun))).
      + intros out t ([v|e] & u & Hv & Hrest); last by destruct Hrest as [-> _].
        destruct Hrest as (current & Hwork & ->).
        destruct (Hstep v u Hv) as [_ (state & Hu & Hpass)].
        exact (proj2 (leave_covered place current n (proj2 (Hrecur v u state Hu Hpass) _ _ Hwork))).
  Qed.
End Pass.

Section Scan.
  Context `{Countable Id}.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable table : pools Id.
  Variable pins : list Id.

  Definition static_probe : rhs_prediction unit Id :=
    λ _ xs ops,
      match Forwarding.predict entries table (body_inputs xs) ops [] with
      | Forwarding.Known v => Forwarding.Known (v,tt)
      | Forwarding.Impossible => Forwarding.Impossible
      | Forwarding.Unknown => Forwarding.Unknown
      end.
  Definition scan_drops code xs n := scan_pass pins static_probe code xs n tt.

  Lemma scan_prefix code xs n :
    scan_drops code xs n = true -> covered_by pins (take n xs).
  Proof. apply pass_prefix. Qed.

  Lemma scan_cons ops place rest xs n v :
    scan_drops (Suite.Evaluate ops place rest) xs n = true ->
    Forwarding.describes (Forwarding.predict entries table (body_inputs xs) ops [])
      (ObjectValue v) ->
    let update := LocalStore.update place v xs in
    covered_by pins update.2 ∧ scan_drops rest update.1 (fresh_width place n) = true.
  Proof.
    unfold scan_drops. cbn [scan_pass]. unfold static_probe. rewrite andb_true_iff.
    destruct (Forwarding.predict _ _ _ _ _) as [[y|z]| |]; try done.
    - intros [_ Hscan] [= ->]. by rewrite andb_true_iff in_pins_correct in Hscan.
    - intros [_ Hscan]. done.
  Qed.

  Context `{EqDecision Name} {W Slot : Type}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable omit : list Name.
  Variable stmt : Expr.statement Name.
  Hypothesis Hvalid : Forwarding.runtime_fact entries (api s).
  Local Notation packed names bs := (store_bindings omit names bs stmt).
  Local Notation body names bs :=
    (suite_effect api model table missing policy s names (packed names bs)).

  Theorem scan_covered names bs xs code n w :
    length xs = length names -> check_suite table names (packed names bs) = Some code ->
    scan_drops code xs n = true ->
    stores_covered api model table missing policy s stmt omit pins names bs xs w ∧
    (∀ out t, body names bs xs w out t -> covered_by pins (take n out.1)).
  Proof.
    intros Hlen Hcheck Hscan.
    refine (pass_covered pins static_probe api model missing policy s omit stmt
      table (λ _ _, True) _ names bs xs code n w tt Hlen Hcheck I Hscan).
    intros ns vs rhs ops before v after q _ Hlength Hops Hstep.
    have Hknown := Forwarding.predicted_identity _ _ _ Hvalid _ _ _ _ _ _ _ Hlength Hops Hstep.
    unfold static_probe. by destruct (Forwarding.predict _ _ _ _ _).
  Qed.
End Scan.
