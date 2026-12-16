From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionEval FrameProjection ServiceUse
  DescriptorLower StatementRaise CatchDecision Block StoredRelease StoredSelect StoredEffects
  StoredPrediction StoredProjection GetterHeap GetterProgram OperandProgram OperandOutcome
  OperandPreview OperandLayout.

(* Run the field access by a nested request on the same stack.
   Any private implementation satisfying the shared projection
   can reuse the public analysis and its choice of slots. *)
Section Projection.
  Context {V : Type}.
  Variable api : expression_runtime V nat.
  Definition request_api (_ : handler_stack nat) :=
    with_lookup api (λ x name, call_object api 3 [x;name]).
  Variable view : V -> access_state.
  Variable valid : V -> Prop.
  Local Notation rel := (ProjectPrediction.related view valid eq).
  Hypothesis Hcalls : projects_calls view valid operand_calls (call_object api).
  Variable s : handler_stack nat.

  Lemma projected_profile :
    sound_prediction twice twice_probe request_api s rel.
  Proof.
    apply (Predict.prediction_checked sample_profile request_api s rel twice).
    - eapply (ProjectPrediction.transfer_services view valid eq sample_profile
        operand_source_api); last exact forecast_services.
      intros q [name|x key|x|z] H; try by exfalso; apply H.
      exact (ProjectPrediction.field_by_call view valid operand_source_api (request_api s)
        Hcalls 3 x key (operand_service_run _ _) (λ _ _ _, iff_refl _)).
    - exact (ProjectPrediction.transfer_calls view valid eq sample_profile
        operand_source_api (request_api s) Hcalls forecast_calls).
  Qed.

  Context {Slot : Type}.
  Variable model : handler_stack nat -> context_model V nat Slot nat.
  Variable policy : handler_stack nat -> catch_policy V nat.

  Theorem projected_twice v pins abort release plan mode post :
    valid v -> with_pins pins abort (view v) = Some plan -> silent_for pins release ->
    (evaluate_block (request_api s) mode twice (sample_args abort) v post <->
      plan_observation twice discard_both (sample_args abort) request_api s
        release no_bits plan mode v post).
  Proof.
    intros Hv Hplan Hrelease.
    eapply (choice_sound twice discard_both twice_probe pins (sample_args abort) (view v)
      request_api model inactive_unavailable policy s rel release no_bits); first done.
    destruct plan; first done. split; [apply projected_profile|done].
  Qed.
End Projection.
