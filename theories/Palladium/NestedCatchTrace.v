From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression StatementSlots Statements StatementTrace
  StatementRaise StatementFinally CatchSlot CatchDecision CatchJobs CatchTrace CatchHeap CatchProgram
  CatchCalls CatchGuards CatchLocalTrace NestedCatch NestedCatchRuns NestedCatchProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Local Notation suite := (suite_effect effective checked_context catch_table
  inactive_unavailable catch_model).
Local Notation arms := (handler_effect effective checked_context catch_table
  inactive_unavailable catch_model).
Local Notation run_guard := (statement_expression (effective inside_inner)
  catch_table outer_names (Expr.Return inner_guard)).

Lemma first_throws kind :
  transition_at (suite catch_scope layered_names outer_subject (layered_args kind))
    unlinked (layered_args kind,Raised 13) unlinked.
Proof.
  exact (handler_call_for layered_names catch_scope (layered_args kind)
    "fail" "x" 14 6 unlinked eq_refl eq_refl).
Qed.

Lemma second_throws kind :
  transition_at (suite caught outer_names inner_subject (with_outer kind))
    unlinked (with_outer kind,Raised 17) layered_after.
Proof.
  exact (handler_call_for outer_names caught (with_outer kind)
    "fail" "outer" 14 13 unlinked eq_refl eq_refl).
Qed.

Lemma guard_second kind :
  effect_at (test_catch (catch_model inside_inner) 17 run_guard (with_outer kind))
    layered_after (Returned (second_matches kind)) layered_after.
Proof.
  eapply chain_success_at with (value:=second_id kind) (mid:=layered_after).
  - exact (guard_call_for outer_names inside_inner (with_outer kind)
      "echo" "second" 8 (second_id kind) layered_after eq_refl eq_refl).
  - intros out u. split; [by destruct kind; intros [_ H]|by destruct kind; intros H; split].
Qed.

Lemma choose_inner kind :
  transition_at (suite caught outer_names inner_source (with_outer kind))
    unlinked (with_outer kind,inner_answer kind) layered_after.
Proof.
  eapply recovered_at with (e:=17) (ys:=with_outer kind) (u:=layered_after).
  - apply second_throws.
  - apply (select_at _ _ _ _ _ _ _ _ _ _ (guard_second kind)).
    unfold inner_answer. destruct (second_matches kind).
    + apply (arm_at _ _ _ _ 17).
      exact (handler_call_for inner_names inside_inner (with_inner kind)
        "echo" "inner" 8 17 layered_after eq_refl eq_refl).
    + intros out t. by apply raise_same.
Qed.

(* After a return, the local [inner] and the handled frame for 17
   are both gone. A propagating failure instead makes 17 visible
   to cleanup, with 13 still in an older handled frame. *)
Definition cleanup_active kind := if second_matches kind then 13 else 17.
Lemma restored_for_cleanup kind :
  visible_handler (exit_stack caught (inner_answer kind)) = Some (cleanup_active kind).
Proof. by destruct kind. Qed.

Definition cleanup_answer mode kind : api_result nat nat :=
  match mode with
  | ResumeExit => Returned 13
  | OverrideExit => Raised (cleanup_active kind)
  end.

Lemma cleanup_second mode kind :
  transition_at (suite (exit_stack caught (inner_answer kind)) outer_names
    (layered_cleanup mode) (with_outer kind)) layered_after
    (with_outer kind,cleanup_answer mode kind) layered_after.
Proof.
  destruct mode.
  - exact (handler_call_for outer_names (exit_stack caught (inner_answer kind)) (with_outer kind)
      "echo" "outer" 8 13 layered_after eq_refl eq_refl).
  - intros out u. by apply raise_same, restored_for_cleanup.
Qed.

Lemma complete_inner mode kind :
  transition_at (suite caught outer_names
    (Suite.Finally mode inner_source (layered_cleanup mode)) (with_outer kind))
    unlinked (with_outer kind,layered_answer mode kind) layered_after.
Proof.
  replace (with_outer kind,layered_answer mode kind) with
    (final_slots mode (inner_answer kind) (with_outer kind,cleanup_answer mode kind))
    by (destruct mode,kind; done).
  apply (finally_at _ _ _ _ _ _ _ _ _ _ (choose_inner kind)).
  apply cleanup_second.
Qed.

Theorem layered_exact mode kind :
  transition_at (layered_action mode (layered_args kind))
    unlinked (layered_result mode kind) layered_after.
Proof.
  eapply recovered_at with (e:=13) (ys:=layered_args kind) (u:=unlinked).
  - apply first_throws.
  - have Hfirst := target_exact_for layered_names (layered_args kind)
      "echo" "first" 8 31 eq_refl eq_refl.
    apply (select_at _ _ _ _ _ _ _ _ _ _ Hfirst).
    exact (arm_at _ 13 (layered_args kind) unlinked 13 (layered_args kind) _ _
      (complete_inner mode kind)).
Qed.
