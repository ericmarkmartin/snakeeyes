From Stdlib Require Import Bool ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame StatementSlots Statements
  StatementRaise StatementAssign CatchDecision NestedCatch NestedCatchRuns StoredLocals StoredBlock
  StoredRelease StoredExecution StoredForward Block.

Definition fresh_width (place : LocalStore.site) n :=
  match place with LocalStore.Save None => S n | _ => n end.

Section Scan.
  Context `{Countable Id}.
  Variable entries : Forwarding.rules (Id:=Id).
  Variable table : pools Id.
  Variable pins : list Id.

  Definition in_pins (xs : list Id) := bool_decide (Forall (λ x, x ∈ pins) xs).

  Lemma in_pins_correct xs : in_pins xs = true <-> covered_by pins xs.
  Proof. by rewrite /in_pins bool_decide_eq_true Forall_forall. Qed.

  (* Each fresh slot extends the prefix to release on either exit.
     Check it before the RHS because a failed call can return with
     no new writes. The final expression needs no alias prediction. *)
  Fixpoint scan_drops (code : Suite.code) xs width :=
    in_pins (take width xs) &&
    match code with
    | Suite.Leaf (Stmt.Finish _) => true
    | Suite.Evaluate ops place rest =>
        match Forwarding.predict entries table (body_inputs xs) ops [] with
        | Forwarding.Impossible => true
        | Forwarding.Known (ObjectValue v) =>
            let update := LocalStore.update place v xs in
            in_pins update.2 && scan_drops rest update.1 (fresh_width place width)
        | _ => false
        end
    | _ => false
    end.

  Lemma scan_prefix code xs n :
    scan_drops code xs n = true -> covered_by pins (take n xs).
  Proof.
    destruct code; cbn [scan_drops]; rewrite andb_true_iff;
      intros [Hpre _]; by apply in_pins_correct.
  Qed.

  Lemma scan_cons ops place rest xs n v :
    scan_drops (Suite.Evaluate ops place rest) xs n = true ->
    Forwarding.describes (Forwarding.predict entries table (body_inputs xs) ops [])
      (ObjectValue v) ->
    let update := LocalStore.update place v xs in
    covered_by pins update.2 ∧ scan_drops rest update.1 (fresh_width place n) = true.
  Proof.
    cbn [scan_drops]. rewrite andb_true_iff.
    destruct (Forwarding.predict _ _ _ _ _) as [[y|z]| |]; try done.
    - intros [_ Hscan] [= ->]. by rewrite andb_true_iff in_pins_correct in Hscan.
    - intros [_ Hscan]. done.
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
    induction bs as [|[name rhs] rest IH] in names,xs,code,n,w |- *;
      intros Hlen Hcode Hscan;
      have Hprefix := scan_prefix _ _ _ Hscan.
    - split; first done. by intros out t [-> _].
    - apply checked_eval in Hcode as (ops & tail & -> & Hrhs & Htail).
      pose (target := slot_for omit names name).
      pose (place := LocalStore.locate target names).
      have Hstep v u (Hv : statement_expression (api s) table names (Expr.Return rhs)
          xs w (Returned v) u) :=
        scan_cons ops place tail xs n v Hscan
          (Forwarding.predicted_identity _ _ _ Hvalid _ _ _ _ _ _ _ Hlen Hrhs Hv).
      have Hnext v u Hv := IH _ _ _ _ u (LocalStore.length_after target names v _ Hlen)
        Htail (proj2 (Hstep v u Hv)).
      split.
      + intros v u Hv. split; first exact (proj1 (Hstep v u Hv)).
        destruct (Hnext v u Hv) as [Hr Hcovered]. split; first done.
        intros out t Hrun. exact (proj1 (leave_covered place out n (Hcovered _ _ Hrun))).
      + intros out t ([v|e] & u & Hv & Hrest); last by destruct Hrest as [-> _].
        destruct Hrest as (current & Hwork & ->).
        exact (proj2 (leave_covered place current n (proj2 (Hnext v u Hv) _ _ Hwork))).
  Qed.
End Scan.
