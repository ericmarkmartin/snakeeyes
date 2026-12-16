From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallStack Participants
  Length Integral Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame FrameControl StackWP ForcedSteps ForcedFrame ForcedStack ForcedReturn.

Section Length.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation trace := (forced (stack_sequence p)).
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation entry x := (Executing (inl (FrameCode table inputs
    (Evaluating [ObjectValue x] [MeasureLength; MakeInteger])))).
  Local Notation tag := (λ n : length_value (scalar_bound api), ScalarValue (Id:=Id) (length_Z n)).

  (* The call can fail before construction, or in the constructor
     after producing an intermediate scalar. The traces make those
     cases distinct even if they raise the same object. *)
  Lemma force_measure_error ks x w e after :
    effect_at (raw_length api x) w (Raised e) after ->
    trace 2 (entry x ks) (w,None) (Returning (Raised e) ks) (after,Some e).
  Proof.
    intros Hsize. eapply force_python.
    { eapply unique_instruction; first done. exact (lift_value_at tag _ _ _ _ Hsize). }
    exact (force_response _ _ _ _ _ _ ks (Raised e) after).
  Qed.

  Lemma force_measure_box (ints : integral_model W Id Id) ks x w n mid r after :
    wrap_integer api = box_integer ints ->
    effect_at (raw_length api x) w (Returned n) mid ->
    effect_at (box_length ints n) mid r after ->
    trace (2 + response_steps r) (entry x ks) (w,None) (Returning r ks) (after,pending r).
  Proof.
    intros Hwrap Hsize Hbox. eapply force_python.
    { eapply unique_instruction; first done. exact (lift_value_at tag _ _ _ _ Hsize). }
    apply force_return_instruction; [done|done|].
    change (effect_at (wrap_effect api (tag n)) mid (tagged_exit ObjectValue r) after).
    rewrite /wrap_effect Hwrap. exact (lift_value_at ObjectValue _ _ _ _ Hbox).
  Qed.
End Length.
