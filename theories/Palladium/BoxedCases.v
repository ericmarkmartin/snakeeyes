From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral Interop CallExecution
  NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionLength
  FrameSpecialize LengthSpecialize StackProgram SavedGlobalModel BoxedModel BoxedHeap
  BoxedProgram BoxedRuns.

(* Recover the unoptimized source statement using the semantic
   evidence at this dispatch. It describes the actual call result,
   including exceptions, in the linked runtime of either program. *)
Theorem boxed_original opt mode w :
  effect_at (frame_execution (boxed_bodies (LengthCaller None))
      (effective_boxed opt mode) length_args) w (length_exit mode w) EchoInstalled.
Proof.
  intros out after.
  rewrite -(specialized_entry (boxed_dispatch opt) (boxed_api mode) boxed_bodies
    (callbacks (reject_call 7)) (LengthCaller (capture_target opt w)) 10 length_args
    w out after (boxed_bodies (LengthCaller None)) (target_snapshot (capture_target opt w))
    cached_ints eq_refl eq_refl (observed_evidence opt mode opt w)).
  rewrite -(call_selected (boxed_calls opt mode) 10 length_args w
    (PythonFrame (LengthCaller (capture_target opt w))) eq_refl).
  apply boxed_effect.
Qed.

Example captured_size opt :
  effect_at (call (boxed_calls opt CacheHit) 10 length_args)
    PickInstalled (Returned 17) EchoInstalled ∧
  exact_integer cached_ints EchoInstalled 17 ∧
  integer_payload cached_ints EchoInstalled 17 = Some 7%Z.
Proof. split; [apply boxed_effect|done]. Qed.

Example switch_raises opt mode :
  effect_at (call (boxed_calls opt mode) 10 length_args) PickAndRaise (Raised 7) EchoInstalled.
Proof. apply boxed_effect. Qed.

Example measurement_raises opt :
  effect_at (call (boxed_calls opt BadSize) 10 length_args)
    PickInstalled (Raised 18) EchoInstalled.
Proof. apply boxed_effect. Qed.

Example integer_raises opt :
  effect_at (call (boxed_calls opt OutOfMemory) 10 length_args)
    PickInstalled (Raised 19) EchoInstalled.
Proof. apply boxed_effect. Qed.

(* Entering the program again after handling any exception uses Echo.
   There is no automatic recovery of the old global binding. *)
Theorem after_rebinding opt mode w out after :
  call (boxed_calls opt mode) 10 length_args w out after ->
  effect_at (call (boxed_calls opt mode) 10 length_args) after (Returned 2) EchoInstalled.
Proof.
  intros Hrun. apply (boxed_effect opt mode w) in Hrun as [_ ->]. apply boxed_effect.
Qed.

Theorem stale_snapshot_rejected opt mode :
  ¬ length_evidence (effective_boxed opt mode) cached_ints (target_snapshot (Some 5)) EchoInstalled.
Proof.
  intros H. destruct (H 12 5 eq_refl eq_refl) as [Hresolve _].
  have Hnext : read_target 12 EchoInstalled (Returned 8) EchoInstalled
    by apply (target_at EchoInstalled).
  apply Hresolve in Hnext as [Hfalse _]. discriminate.
Qed.

Example checked_costs :
  boxed_cost false CacheHit PickInstalled = 24 ∧ boxed_cost true CacheHit PickInstalled = 16 ∧
  boxed_cost false BadSize PickInstalled = 21 ∧ boxed_cost true BadSize PickInstalled = 14 ∧
  boxed_cost false OutOfMemory PickInstalled = 22 ∧ boxed_cost true OutOfMemory PickInstalled = 15.
Proof. done. Qed.
