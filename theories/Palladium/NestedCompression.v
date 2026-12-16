From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Boxing Interop NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionLength FrameSteps FrameBuiltin
  StackProgram Block BlockSingle LengthSpecialize SavedGlobalModel SavedGlobalProgram
  BoxedModel BoxedProgram BlockScalar BlockScalarRuns BlockLengthSlot NestedMeasure NestedExpanded.

(* A common interface for callers. Internal measurements in the
   expanded method may use different primitives. *)
Definition nested_public profile mode :=
  replace_calls (measured_api mode) (call (nested_calls profile mode)).

Lemma measure_absent mode x w :
  x ≠ 2 -> effect_at (measure_action mode x) w (Raised 18) w.
Proof.
  intros Hne out after.
  have Hnone : measure_lookup w x = None.
  { unfold measure_lookup. by destruct (Nat.eqb_spec x 2). }
  split.
  - intros Hrun. destruct (missing_slot Hnone Hrun) as (e & -> & -> & ->). done.
  - intros [-> ->]. apply Missing; done.
Qed.

Lemma nested_boxed_at mode x w :
  effect_at (boxed_size cached_ints (measure_action mode) x) w
    (nested_answer mode x w) (nested_after mode x w).
Proof.
  unfold nested_answer, nested_after. destruct (Nat.eqb_spec x 2) as [->|Hne].
  - intros r after. by rewrite measure_then_box (length_block_effect BoxSaved mode w).
  - apply chain_error_at. by apply measure_absent.
Qed.

(* For the expanded implementation the proof goes through an actual
   nested call. For the other two, a checked expression executes a
   scalar runtime transition followed by the constructor. *)
Theorem nested_callable profile mode :
  builtin_length (nested_public profile mode) cached_ints 5.
Proof.
  intros x w out after.
  change (call (nested_calls profile mode) 5 [x] w out after <->
    boxed_size cached_ints (measure_action mode) x w out after).
  destruct profile.
  - by rewrite (expanded_length mode x w) (nested_boxed_at mode x w).
  - rewrite (executed_single (measured_api mode) (nested_bodies Compressed)
      nested_select (callbacks (reject_call 7)) MeasureBuiltin (boxed_length_body 6)
      5 [x] w _ _ eq_refl eq_refl).
    by apply boxed_length_execution.
  - rewrite (executed_single (measured_api mode) (nested_bodies Inlined)
      nested_select (callbacks (reject_call 7)) MeasureBuiltin (boxed_length_body 6)
      5 [x] w _ _ eq_refl eq_refl).
    by apply boxed_length_execution.
Qed.

Theorem nested_builtin_result profile mode x w :
  effect_at (call (nested_calls profile mode) 5 [x]) w
    (nested_answer mode x w) (nested_after mode x w).
Proof.
  intros out after. transitivity (boxed_size cached_ints (measure_action mode) x w out after).
  - exact (nested_callable profile mode x w out after).
  - apply nested_boxed_at.
Qed.

Theorem nested_evidence profile mode w :
  length_evidence (nested_public profile mode) cached_ints
    (target_snapshot (Some (selected_target w))) w.
Proof.
  intros name f Hget Hallowed.
  change (Nat.eqb 5 f = true) in Hallowed. apply Nat.eqb_eq in Hallowed as <-.
  cbn [target_snapshot observed_binding] in Hget.
  destruct (Nat.eqb_spec name 12) as [Hname|]; last done. subst name.
  injection Hget as Hget. split; last apply nested_callable.
  have H := target_at w. by rewrite Hget in H.
Qed.
