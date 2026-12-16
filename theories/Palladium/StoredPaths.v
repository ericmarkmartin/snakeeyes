From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionStack NativeStack.
From SnakeEyes.Palladium Require Import Named Expression ExpressionFrame ExpressionCalls
  ExpressionEval ExpressionEffects FrameControl Segment InlineExpression Block Flow FlowCompiler
  Phases PhaseRuns ManagerJobs StatementSlots StatementAssign Statements StatementRaise
  StatementTrace WithTailRuns NestedCatch NestedCatchRuns NestedCatchStack StackFailure
  CatchHeap CatchProgram CatchCalls AssignProgram AssignTrace StoredLocals StoredBlock
  StoredRelease StoredExecution StoredBinding StoredWrite.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The original lexical compiler emits three saves. The suite has one
   new slot, one overwritten argument and one expression statement. *)
Definition saved_job := suite_stack checked_stack caught unused_managers id catch_table
  inactive_unavailable catch_model write_try.
Definition saved_action :=
  suite_effect effective checked_context catch_table inactive_unavailable catch_model
    caught write_caught_names save_current.

Lemma saved_runs c :
  job_effect (saved_job (saved_inputs c)) unlinked None
    (saved_action (saved_inputs c) unlinked) local_pending.
Proof.
  exact (stack_suite_exact_at checked_stack caught unused_managers catch_api
    (frame_participant catch_api no_frames) (single_segment catch_api no_frames)
    (λ s, callbacks (rejected_call (call_failure s))) catch_table
    (λ _,route_guard) inactive_unavailable catch_model write_caught_names
    save_current write_try (saved_inputs c) unlinked (frame_returns _ _) (λ _,eq_refl) compact_checked).
Qed.

Lemma echo_progress names xs fn arg f x w :
  fetch fn (zip names (body_inputs xs)) = Some (ObjectValue f) ->
  fetch arg (zip names (body_inputs xs)) = Some (ObjectValue x) ->
  expression_ready (effective caught) catch_table (names : list string) xs (return_call fn arg) w.
Proof.
  intros Hf Hx. unfold expression_ready. rewrite (evaluate_local_call _ _ _ _ _ _ _ Hf Hx).
  rewrite (observe_at _ _ _ _ _ _ _ (checked_call caught f x w)). by destruct (call_answer caught f x).
Qed.

Lemma saved_progress c :
  block_progress effective caught write_block write_hints (saved_inputs c) unlinked.
Proof.
  split; first exact (echo_progress write_caught_names (saved_inputs c)
    "echo" "err" 8 13 _ eq_refl eq_refl).
  intros v u _. split; first exact (echo_progress prepared_names (v::saved_inputs c)
    "transform" "saved" (transform_id c) v _ eq_refl eq_refl).
  intros y m _. split; first exact (echo_progress prepared_names (v::13::write_slots c y)
    "use" "current" (use_object c) y _ eq_refl eq_refl).
  intros z t _. exact (echo_progress prepared_names (v::13::write_slots c y)
    "echo" "current" 8 y _ eq_refl eq_refl).
Qed.

Definition saved_confirmation release :=
  confirms_flow effective caught write_block write_hints release (λ _,None).

Section Calls.
  Variable c : write_case.
  Variable release : release_action link_world nat.
  Hypothesis Hquiet : silent_for (caller_pins c) release.
  Local Notation initial := (saved_inputs c).
  Local Notation reply := (saved_reply c).
  Local Notation after := (write_after c).

  Theorem confirms_saved :
    transition_at (saved_confirmation release initial) unlinked reply after.
  Proof.
    intros out t. split.
    - intros [Hrel _]. apply (save_result c).
      exact (proj1 (release_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hquiet (write_guarded c) _ _) Hrel).
    - intros [-> ->]. apply (compact_refines effective checked_context inactive_unavailable
        catch_model caught write_block write_hints release _ initial unlinked
        write_try (caller_pins c) compact_checked Hquiet (write_guarded c)).
      by apply (save_result c).
  Qed.

  Theorem paired_routes mode post :
    run_routes (effective caught) (λ _,None) catch_table mode write_routes
      (body_inputs initial) unlinked post <->
    slot_observation mode (block_progress effective caught write_block write_hints initial unlinked)
      (λ out t, writes_with_drops c release out t ∧
        job_finishes (saved_job initial) (unlinked,None) out (t,local_pending out)) post.
  Proof.
    exact (routes_to_job effective checked_context inactive_unavailable catch_model caught
      write_block write_hints release (caller_pins c) Hquiet _ _ _ (write_guarded c) (saved_runs c)
      write_try write_routes _ mode post compact_checked (lexical_checked c)).
  Qed.
End Calls.
