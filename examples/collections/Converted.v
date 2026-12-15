From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Runtime Require Import ConversionExample.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Computed.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Local Notation spec f n err what := (collect_spec (project base f n err overrides)
    runtime receiver owned (Project Mapping what)).
  Local Notation client_fn what := (collect_client (Project Mapping what)).

  Lemma wp_conversion f n err what client api q w :
    let answer := mapping_answer base f n err overrides what Source w in
    exact_dict base w Source = false ->
    fntbl_entry client (client_fn what api) -∗ spec f n err what api -∗
    receiver q Source -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q Source ∗
      new_ref_result runtime owned answer.1 answer.2 v }}.
  Proof.
    intros answer Hother.
    exact (wp_collect_at (project base f n err overrides) runtime receiver owned
      (Project Mapping what) client api q Source w _ _ I
      (projection_at base f n err overrides what Source w Hother)).
  Qed.

  Lemma wp_reentered n client api q xs :
    exact_dict base (start xs) Source = false ->
    fntbl_entry client (impl_client_mapping_values api) -∗ spec Available n None Values api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ∃ y after,
      optional_ref owned (Some y) v ∗ runtime after None ∗
      ⌜Indexed.contents (arrays (observer base)) ListPayload after y = Some (Source :: xs) ∧
        input after = []⌝ }}.
  Proof.
    iIntros (Hother) "Hfn Hapi Hq Hw".
    iPoseProof (wp_conversion Available n None Values client api q (start xs) Hother
      with "Hfn Hapi Hq Hw") as "H".
    destruct (exact_output n ListPayload (start (Source :: xs)) base)
      as (y & after & Hrun & Hout & He & _).
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iExists y,after.
    iEval (rewrite ConversionExample.reentered Hrun) in "H".
    iDestruct "H" as "[$ $]". iPureIntro. by split.
  Qed.

  Lemma wp_diagnostic n client api q xs :
    exact_dict base (start xs) Source = false ->
    fntbl_entry client (impl_client_mapping_values api) -∗
    spec Available n (Some TypeFault) Values api -∗
    receiver q Source -∗ runtime (start xs) None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (saved [Other] (start xs)) (Some Other) }}.
  Proof.
    iIntros (Hother) "Hfn Hapi Hq Hw".
    iPoseProof (wp_conversion Available n (Some TypeFault) Values client api q
      (start xs) Hother with "Hfn Hapi Hq Hw") as "H".
    by iEval (rewrite ConversionExample.explained) in "H".
  Qed.
End Clients.
