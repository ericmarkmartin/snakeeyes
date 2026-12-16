From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack
  CallExecution OpenExecution NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine FrameControl
  FrameSteps FramePositional StackProgram StackRuns Invocation InvocationEcho LocalFrame
  SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.

(* Why check nested calls in both implementations? The original
   selection answers with Echo. For 5(5) only, the proposed rewrite
   would replace it with the body def again(x): return x(x). Under
   the old subcall relation this body looks exactly like Echo. *)
Definition cycle_body (_ : unit) := positional_body 6 ["x"] "x" ["x"].
Definition cycle_base (_ : nat) (xs : list nat) (_ : binding_state) : destination unit callback :=
  if bool_decide (length xs = 1) then NativeEntry Echo else OtherEntry.
Definition cycle_guard : invocation_guard binding_state nat unit callback :=
  λ f xs _, if bool_decide (f = 5 ∧ xs = [5]) then Some (PythonFrame tt) else None.
Definition cycle_select := checked_dispatch cycle_base cycle_guard.
Definition old_program := stack_program cycle_base binding_api cycle_body 7.
Definition cycle_program := stack_program cycle_select binding_api cycle_body 7.
Definition old_calls := stack_semantics old_program.
Definition cycle_calls := stack_semantics cycle_program.

Local Notation python := (frame_participant binding_api cycle_body).
Local Notation native := (callbacks (W:=binding_state) (reject_call 7)).
Local Notation evidence := (invocation_evidence cycle_base cycle_guard python native).

Lemma old_answer w : effect_at (call old_calls 5 [5]) w (Returned 5) w.
Proof.
  intros r u. rewrite (call_selected old_calls 5 [5] w (NativeEntry Echo) eq_refl).
  apply native_echo_run.
Qed.

Lemma again_calls calls w out after :
  invoke_body python native calls (PythonFrame tt) 5 [5] w out after <->
  calls 5 [5] w out after.
Proof.
  rewrite invoke_frame. apply (positional_execution (replace_calls binding_api calls)
    6 ["x"] "x" ["x"] [5] [ReadLocal 0;ReadLocal 0;InvokeObject 1] 5 [5]); [done|done|by constructor].
Qed.

Lemma old_evidence : evidence (call old_calls).
Proof.
  intros f xs w key. rewrite /cycle_guard. case_bool_decide as H; last done.
  destruct H as [-> ->]. intros [= <-] r u.
  have Hsel : cycle_base 5 [5] w = NativeEntry Echo by done.
  rewrite Hsel again_calls invoke_echo. apply old_answer.
Qed.

Lemma no_completed_cycle w out after : ¬ call cycle_calls 5 [5] w out after.
Proof.
  pose (P := (λ (f : nat) xs (_ : binding_state) (_ : api_result nat nat)
    (_ : binding_state), f = 5 -> xs = [5] -> False)).
  have Hclosed : ∀ f xs s r u, local_dispatch cycle_select python native P f xs s r u ->
    P f xs s r u.
  { intros f xs s r u Hrun -> ->.
    change (invoke_body python native P (PythonFrame tt) 5 [5] s r u) in Hrun.
    exact (proj1 (again_calls P s r u) Hrun eq_refl eq_refl). }
  intros Hrun. by apply (call_induction cycle_select python native P Hclosed _ _ _ _ _ Hrun).
Qed.

Theorem new_evidence_fails : ¬ evidence (call cycle_calls).
Proof.
  intros H. apply (no_completed_cycle PickInstalled (Returned 5) PickInstalled).
  apply (checked_complete _ _ _ _ H). by apply old_answer.
Qed.

Theorem recursive_extension_loses_result w :
  stack_terminates old_program (Dispatching 5 [5] []) (w,None) (Returned 5) w ∧
  (∀ r u, ¬ stack_terminates cycle_program (Dispatching 5 [5] []) (w,None) r u).
Proof.
  split.
  - rewrite call_termination. by apply old_answer.
  - intros r u. rewrite call_termination. apply no_completed_cycle.
Qed.
