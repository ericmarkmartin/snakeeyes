From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack.
From SnakeEyes.Palladium Require Import Expression StatementSlots Statements StatementTrace
  StatementRaise StatementAssign StatementAssignTrace CatchSlot CatchJobs CatchDecision CatchTrace
  CatchHeap CatchProgram CatchCalls CatchGuards CatchLocalTrace
  NestedCatch NestedCatchRuns NestedCatchProgram AssignProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Local Notation suite := (suite_effect effective checked_context catch_table
  inactive_unavailable catch_model).
Local Notation arms := (handler_effect effective checked_context catch_table
  inactive_unavailable catch_model).
Local Notation guarded := (statement_expression (effective inside_inner)
  catch_table write_caught_names (Expr.Return write_guard)).
Local Notation saved := (suite caught prepared_names).
Local Notation body := (suite caught write_caught_names).

Lemma write_throws c :
  transition_at (suite catch_scope write_names write_start (write_args c))
    unlinked (write_args c,Raised 13) unlinked.
Proof.
  exact (handler_call_for write_names catch_scope (write_args c)
    "fail" "current" 14 (initial_current c) unlinked eq_refl eq_refl).
Qed.

Lemma use_after_store c :
  failure_at c ≠ InTransform ->
  transition_at (saved use_current (13::13::write_slots c 13))
    unlinked (13::13::written c,write_attempt c) (write_after c).
Proof.
  have Hstep := guard_call_for prepared_names caught (13::13::write_slots c 13)
    "use" "current" (use_object c) 13 unlinked eq_refl eq_refl.
  have Hlast := handler_call_for prepared_names caught (13::13::write_slots c 13)
    "echo" "current" 8 13 unlinked eq_refl eq_refl.
  destruct c as [[] catches same]; intros H; first done.
  - exact (assignment_failed _ _ _ _ _ 17 layered_after Hstep).
  - exact (assignment_completed _ _ _ _ _ 13 unlinked _ _ Hstep Hlast).
Qed.

Lemma replace_result c :
  transition_at (saved replace_current (13::13::write_args c))
    unlinked (13::13::written c,write_attempt c) (write_after c).
Proof.
  have Hstep := guard_call_for prepared_names caught (13::13::write_args c)
    "transform" "saved" (transform_id c) 13 unlinked eq_refl eq_refl.
  have Hnext := use_after_store c.
  destruct c as [[] catches same].
  - exact (assignment_failed _ _ _ _ _ 17 layered_after Hstep).
  - exact (assignment_completed _ _ _ _ _ 13 unlinked _ _ Hstep (Hnext ltac:(done))).
  - exact (assignment_completed _ _ _ _ _ 13 unlinked _ _ Hstep (Hnext ltac:(done))).
Qed.

Lemma save_result c :
  transition_at (body save_current (13::write_args c))
    unlinked (13::written c,write_attempt c) (write_after c).
Proof.
  have Hsave := guard_call_for write_caught_names caught (13::write_args c)
    "echo" "err" 8 13 unlinked eq_refl eq_refl.
  exact (assignment_completed _ _ _ _ _ 13 unlinked _ _ Hsave (replace_result c)).
Qed.

Lemma write_guard_result c :
  effect_at (test_catch (catch_model inside_inner) 17 guarded (13::written c))
    layered_after (Returned (handles_second c)) layered_after.
Proof.
  eapply chain_success_at with (value:=second_type c) (mid:=layered_after).
  - exact (guard_call_for write_caught_names inside_inner (13::written c)
      "echo" "kind" 8 (second_type c) layered_after eq_refl eq_refl).
  - intros out u. split; [by destruct c as [a [] b]; intros [_ H]|
                          by destruct c as [a [] b]; intros H; split].
Qed.

Lemma recover_result c :
  transition_at (arms inside_inner write_caught_names 17 recover_current (13::written c))
    layered_after (13::written c,if handles_second c then Returned (transformed c) else Raised 17)
    layered_after.
Proof.
  apply (select_at _ _ _ _ _ _ _ _ _ _ (write_guard_result c)). destruct (handles_second c).
  - exact (handler_call_for write_caught_names inside_inner (13::written c)
      "echo" "current" 8 (transformed c) layered_after eq_refl eq_refl).
  - intros out t. by apply raise_same.
Qed.

Lemma write_handled c :
  transition_at (body write_inner (13::write_args c))
    unlinked (13::written c,write_reply c) (write_after c).
Proof.
  have Hwork := save_result c. have Hrecover := recover_result c.
  destruct c as [[] catches same].
  - exact (recovered_at _ _ _ _ _ 17 layered_after _ _ Hwork Hrecover).
  - exact (recovered_at _ _ _ _ _ 17 layered_after _ _ Hwork Hrecover).
  - exact (returned_at _ _ _ _ _ 13 unlinked Hwork).
Qed.

Theorem write_exact c :
  transition_at (write_action (write_args c)) unlinked (write_result c) (write_after c).
Proof.
  eapply recovered_at with (e:=13) (ys:=write_args c) (u:=unlinked).
  - apply write_throws.
  - have Hfirst := target_exact_for write_names (write_args c) "echo" "first" 8 31 eq_refl eq_refl.
    apply (select_at _ _ _ _ _ _ _ _ _ _ Hfirst).
    exact (arm_at _ 13 (write_args c) unlinked 13 (written c) _ _ (write_handled c)).
Qed.
