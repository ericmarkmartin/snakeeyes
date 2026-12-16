From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression StatementSlots Statements StatementTrace
  StatementRaise StatementFinally CatchSlot CatchTrace CatchSource CatchHeap CatchProgram
  CatchCalls CatchGuards CatchLocal.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Keep all local changes except for the freshly bound target. In
   particular the clause may have rebound the target to another id. *)
Lemma arm_at {W Id} (body : local_effect W Id Id Id) e xs w current ys r t :
  transition_at (body (e::xs)) w (current::ys,r) t ->
  transition_at (arm_effect true e body xs) w (ys,r) t.
Proof.
  intros H out after. split.
  - intros (inner & Hr & ->). by apply H in Hr as [-> ->].
  - intros [-> ->]. exists (current::ys,r). split; last done. by apply H.
Qed.

Local Notation body t names := (evaluate_statement effective checked_context catch_table t names).
Local Notation suite := (body caught extended_names).
Local Notation arms := (clauses_effect effective checked_context catch_table
  inactive_unavailable catch_model catch_scope bound_names 13).
Definition use_reply c := call_answer caught (use_id c) 13.
Definition use_after c := call_after caught (use_id c) unlinked.
Definition cleanup_reply c (prior : api_result nat nat) := call_answer (exit_stack caught prior) (cleanup_id c) 13.
Definition cleanup_after c (prior : api_result nat nat) w := call_after (exit_stack caught prior) (cleanup_id c) w.
Definition resume_local c prior := choose_exit ResumeExit prior (cleanup_reply c prior).

Lemma call_protected c :
  transition_at (body catch_scope bound_names protected_local (bound_args c))
    unlinked (bound_args c,Raised 13) unlinked.
Proof.
  exact (handler_call_for bound_names catch_scope (bound_args c) "fail" "x"
    14 6 unlinked eq_refl eq_refl).
Qed.

(* Cleanup sees the exception currently being handled. Its local
   argument still denotes the original even if use raised 17. *)
Lemma inspect_error c prior w :
  transition_at (body (exit_stack caught prior) extended_names
    (return_argument "cleanup" "err") (extended_args c)) w
    (extended_args c,cleanup_reply c prior) (cleanup_after c prior w).
Proof.
  exact (handler_call_for extended_names (exit_stack caught prior) (extended_args c)
    "cleanup" "err" (cleanup_id c) 13 w eq_refl eq_refl).
Qed.

Example cleanup_after_use_failure :
  visible_handler (exit_stack caught (use_reply FailedUse)) = Some 17 ∧
  cleanup_reply FailedUse (use_reply FailedUse) = Returned 13.
Proof. done. Qed.

Lemma use_result c :
  transition_at (suite use_local (extended_args c)) unlinked
    (extended_args c,resume_local c (use_reply c))
    (cleanup_after c (use_reply c) (use_after c)).
Proof.
  unfold use_local. rewrite evaluate_finally.
  apply (finally_at ResumeExit _ _ _ _ (extended_args c) (use_reply c) (use_after c)
    (extended_args c,cleanup_reply c (use_reply c))).
  - exact (handler_call_for extended_names caught (extended_args c)
      "use" "err" (use_id c) 13 unlinked eq_refl eq_refl).
  - apply inspect_error.
Qed.

Lemma propagated_result c :
  transition_at (suite propagate_local (extended_args c)) unlinked
    (extended_args c,resume_local c (Raised 13)) (cleanup_after c (Raised 13) unlinked).
Proof.
  unfold propagate_local. rewrite evaluate_finally.
  apply (finally_at ResumeExit _ _ _ _ (extended_args c) (Raised 13) unlinked
    (extended_args c,cleanup_reply c (Raised 13))).
  - intros out t. by apply raise_same.
  - apply inspect_error.
Qed.

Lemma selected_local c :
  transition_at (arms match_target (bound_args c)) unlinked (bound_result c) (bound_after c).
Proof.
  have Hfirst := target_exact_for bound_names (bound_args c)
    "probe" "target" 8 (target_type c) eq_refl eq_refl.
  have Hbase := target_exact_for bound_names (bound_args c)
    "probe" "base" 8 (base_type c) eq_refl eq_refl.
  have Huse := arm_at _ 13 (bound_args c) _ 13 (bound_args c) _ _ (use_result c).
  have Hraise := arm_at _ 13 (bound_args c) _ 13 (bound_args c) _ _ (propagated_result c).
  apply (select_at _ _ _ _ _ _ _ _ _ _ Hfirst).
  destruct c; first [exact Huse|apply (select_at _ _ _ _ _ _ _ _ _ _ Hbase)].
  - exact Hraise.
  - exact Hraise.
  - intros out t. by apply raise_same.
Qed.

Theorem bound_exact c :
  transition_at (bound_action (bound_args c)) unlinked (bound_result c) (bound_after c).
Proof.
  eapply recovered_at with (e:=13) (ys:=bound_args c) (u:=unlinked).
  - apply call_protected.
  - apply selected_local.
Qed.
