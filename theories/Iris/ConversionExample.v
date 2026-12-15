From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Runtime Require Import ConversionExample.
From SnakeEyes.Iris Require Import Contract Ownership Methods RootedOperation Publication
  Sequence GraphTransition RootExchange Realization ExchangeOperation ConversionProgram
  FastProgram MappingProgram HintExample ArrayClient ArrayEnd.

(* The inner list call uses the checked array implementation. Its
   returned handle survives the separate release of the outer iterator. *)
Section Worker.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable base : collection_model world obj obj.
  Variable ops : sequence_ops world obj obj.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Variable f : failure.
  Variable n : length_value maximum.
  Variable err : option obj.
  Local Notation p := (plan f n err).
  Local Notation worker := (ArrayClient.entry γ η f n ListPayload).
  Local Notation seq := (ConversionExample.sequence base ops).

  Lemma service : ⊢ list_service γ pool η kept p worker.
  Proof.
    iPoseProof (ArrayClient.implementation γ η f n) as "#H".
    iApply (deterministic runtime hold (collect_iterator (protocol f n) ListPayload)
      (make_list p) worker (λ x, evaluate_ok f n x ListPayload) with "H").
  Qed.

  Lemma fast_service :
    ⊢ fast_spec runtime (logical_handle hold) (fast_profile base ops f n err)
      FastProgram.message (FastProgram.entry γ pool η kept p worker seq detail).
  Proof.
    iApply (FastProgram.implementation γ pool η kept p worker seq detail
      (final_shape base f n err) with "[]"). iApply service.
  Qed.

  Lemma method_service responses what :
    ⊢ MappingProgram.method_spec γ pool η kept p worker (method responses) (observer base) what.
  Proof.
    iApply (MappingProgram.implementation γ pool η kept p worker (method responses)
      (observer base) what (final_shape base f n err) with "[]"). iApply service.
  Qed.

  Lemma run_fast x msg w :
    let answer := fast_answer base ops f n err x msg w in
    hold x -∗ runtime w None ==∗
      hold x ∗ success_refs hold answer.1 ∗ runtime answer.2 (pending answer.1).
  Proof.
    intros answer. iIntros "Hx Hw".
    iApply (FastProgram.execute γ pool η kept p worker seq detail pool_live
      (ArrayClient.realize γ η f n ListPayload) x msg w (final_shape base f n err)
      with "[] Hx Hw"). iApply service.
  Qed.

  Lemma run_method responses what x w :
    let answer := mapping_answer base f n err responses what x w in
    exact_dict base w x = false ->
    hold x -∗ runtime w None ==∗
      hold x ∗ success_refs hold answer.1 ∗ runtime answer.2 (pending answer.1).
  Proof.
    intros answer Hother. iIntros "Hx Hw".
    iApply (MappingProgram.execute γ pool η kept p worker (method responses)
      (observer base) what pool_live (ArrayClient.realize γ η f n ListPayload)
      x w Hother (final_shape base f n err) with "[] Hx Hw"). iApply service.
  Qed.
End Worker.
