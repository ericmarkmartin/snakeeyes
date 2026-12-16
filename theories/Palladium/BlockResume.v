From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine FrameControl
  StackWP ForcedSteps ForcedFrame ForcedStack ForcedReturn Block BlockControl BlockForced.

Section Resume.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (block_participant api bodies) native).
  Local Notation trace := (forced (stack_sequence p)).

  Lemma force_block_response ks table inputs out w :
    trace (response_steps out)
      (Executing (inl (FrameCode table inputs (completed_operation out),None)) ks)
      (w,pending out) (Returning out ks) (w,pending out).
  Proof.
    destruct out as [x|e].
    - eapply force_python; first (eapply unique_segment; apply unique_result).
      eapply force_python; first by apply (unique_block_reply _ _ _ _ (Returned x) w); left.
      constructor.
    - eapply force_python; first by apply (unique_block_reply _ _ _ _ (Raised e) w); left.
      constructor.
  Qed.

  (* A call used as the entire result of the final expression. *)
  Lemma force_block_tail ks table inputs out w :
    trace (S (response_steps out))
      (Returning out (inl (FrameSave table inputs [] [],None) :: ks)) (w,pending out)
      (Returning out ks) (w,pending out).
  Proof.
    apply (force_resume p _ _ w out). destruct out; apply force_block_response.
  Qed.

  (* A call used to initialize the next local. The saved inputs and
     every remaining instruction survive a successful return. *)
  Lemma force_block_store ks table inputs rest x w :
    trace 3 (Returning (Returned x)
        (inl (FrameSave table inputs [] [],Some rest) :: ks)) (w,None)
      (Executing (inl (begin_segments table (ObjectValue x :: inputs) rest)) ks) (w,None).
  Proof.
    apply (force_resume p _ _ w (Returned x)).
    eapply force_python; first (eapply unique_segment; apply unique_result).
    eapply force_python; first apply unique_store.
    constructor.
  Qed.

  (* A failed call bypasses both the rest of its expression and all
     subsequent initializers, regardless of the operand stack. *)
  Lemma force_block_error ks saved e w :
    trace 2 (Returning (Raised e) (inl saved :: ks)) (w,Some e)
      (Returning (Raised e) ks) (w,Some e).
  Proof.
    apply (force_resume p _ _ w (Raised e)). destruct saved as [[table inputs stack code] tail].
    eapply force_python; first by apply (unique_block_reply _ _ _ _ (Raised e) w); right; exists e.
    constructor.
  Qed.
End Resume.
