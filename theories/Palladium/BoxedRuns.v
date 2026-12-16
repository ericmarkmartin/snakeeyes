From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Integral Interop CallStack.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionTransition StackWP
  ForcedSteps ForcedStack ForcedCalls ForcedReturn SavedGlobalModel BoxedModel BoxedHeap
  BoxedProgram BoxedSafety BoxedSteps.

Definition length_exit mode w :=
  match w with
  | PickInstalled => length_reply mode
  | PickAndRaise => Raised 7
  | EchoInstalled => Returned 2
  end.

(* Includes final response, dispatch and stack movement, independent
   of any cost model for a real interpreter or machine instructions. *)
Definition boxed_cost (opt : bool) mode w :=
  match w with
  | PickInstalled => if opt then 12 + length_tail_cost mode
                     else 18 + length_tail_cost mode + response_steps (length_reply mode)
  | PickAndRaise => if opt then 12 else 14
  | EchoInstalled => 20
  end.

Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Local Notation start := (Dispatching 10 length_args []).

Section Execution.
  Variable opt : bool.
  Variable mode : length_mode.
  Local Notation p := (boxed_program opt mode).
  Local Notation m := (boxed_calls opt mode).
  Local Notation trace := (forced (stack_sequence p)).

  Lemma switch_committed w :
    trace (length_start_cost opt w + (4 + response_steps (switch_answer w))) start (w,None)
      (Returning (switch_answer w) [length_cont opt w]) (EchoInstalled,pending (switch_answer w)).
  Proof. exact (append (length_suspends opt mode [] w) (length_argument opt mode _ w)). Qed.

  Theorem boxed_forced w :
    trace (boxed_cost opt mode w) start (w,None)
      (CallStack.Finished (length_exit mode w)) (EchoInstalled,pending (length_exit mode w)).
  Proof.
    destruct w.
    - have Hstart := switch_committed PickInstalled.
      have Hfast := inlined_length opt mode [].
      have Hcall := append (call_length_target opt mode [] 5)
        (append (entered_length opt mode _) (length_done opt mode [] (length_reply mode))).
      have Hend := force_finish p EchoInstalled (length_reply mode).
      destruct opt, mode; first
        [exact (append Hstart (append Hfast Hend))|exact (append Hstart (append Hcall Hend))].
    - have Hstart := switch_committed PickAndRaise.
      have Habort := length_aborted opt mode [].
      have Hend := force_finish p EchoInstalled (Raised 7).
      destruct opt; exact (append Hstart (append (Habort _ _) Hend)).
    - have Hstart := switch_committed EchoInstalled.
      have Hcall := append (call_length_target opt mode [] 8)
        (append (entered_shadow opt mode _) (length_done opt mode [] (Returned 2))).
      have Hend := force_finish p EchoInstalled (Returned 2).
      destruct opt; exact (append Hstart (append Hcall Hend)).
  Qed.

  Theorem boxed_trace w k out σ :
    nsteps (Λ := stack_language p) k ([start],(w,None)) []
      ([CallStack.Finished out],σ) <->
      k = boxed_cost opt mode w ∧ out = length_exit mode w ∧
        σ = (EchoInstalled,pending (length_exit mode w)).
  Proof. exact (forced_exact _ _ _ _ _ _ _ _ _ (boxed_forced w)). Qed.

  Theorem boxed_effect w :
    effect_at (call m 10 length_args) w (length_exit mode w) EchoInstalled.
  Proof. apply (forced_call _ _ _ _ _ _ _ (boxed_forced w)). Qed.

  Theorem boxed_expression w :
    effect_at (frame_execution (boxed_bodies (LengthCaller (capture_target opt w)))
      (effective_boxed opt mode) length_args) w (length_exit mode w) EchoInstalled.
  Proof.
    apply (forced_python_entry (boxed_dispatch opt) (boxed_api mode) boxed_bodies _
      (LengthCaller (capture_target opt w)) 10 length_args w (boxed_cost opt mode w));
      [done|apply boxed_forced].
  Qed.

  Theorem boxed_adequacy w :
    adequate (Λ := stack_language p) NotStuck start (w,None)
      (λ out σ, out = length_exit mode w ∧ σ = (EchoInstalled,pending (length_exit mode w)) ∧
        heap_closed (integer_heap σ.1) ∧
        Forall (live (integer_heap σ.1)) (exit_identity out :: 10 :: length_args)).
  Proof.
    eapply (exact_call_post p _ _ _ _ _
      (λ r after, heap_closed (integer_heap after) ∧
        Forall (live (integer_heap after)) (exit_identity r :: 10 :: length_args))).
    - apply boxed_effect.
    - apply boxed_stack_safe.
  Qed.
End Execution.

(* Two complete machines, each linked against its own implementation.
   No assumption equating their nested call semantics is needed. *)
Theorem same_boxed_result mode w out final :
  (∃ k, nsteps (Λ := stack_language (boxed_program false mode)) k ([start],(w,None)) []
    ([CallStack.Finished out],final)) <->
  (∃ k, nsteps (Λ := stack_language (boxed_program true mode)) k ([start],(w,None)) []
    ([CallStack.Finished out],final)).
Proof.
  split; intros [k Hrun].
  - apply (boxed_trace false mode w k out final) in Hrun as (_ & -> & ->).
    exists (boxed_cost true mode w). by apply (boxed_trace true mode).
  - apply (boxed_trace true mode w k out final) in Hrun as (_ & -> & ->).
    exists (boxed_cost false mode w). by apply (boxed_trace false mode).
Qed.
