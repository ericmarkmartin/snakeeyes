From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Length
  Indexed Collections Sequence SequenceIterator ListConversion MappingOutput FastInput
  ConversionProgram ConversionDispatch HintExample ArrayResize ArrayDrainExample
  ArrayClient ArrayEnd ArrayExecution ArrayOrder ArrayAvailable.
From SnakeEyes.Runtime Require Import ConversionExample.
From SnakeEyes.CAPI Require Import Binary CString Reference Sequence.
From SnakeEyes.Examples.Sequence Require Import Code Fast.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable ops : sequence_ops world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Local Notation run := (fast_answer base ops).
  Local Notation spec f n err := (fast_spec (fast_profile base ops f n err)
    runtime receiver owned).

  Lemma wp_conversion f n err client api p q x msg w :
    let answer := run f n err x msg w in
    fntbl_entry client (impl_client_fast api) -∗ spec f n err api -∗
    receiver p x -∗ cstring q msg -∗ runtime w None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p x ∗
      new_ref_result runtime owned answer.1 answer.2 v }}.
  Proof.
    intros answer.
    exact (wp_fast_at (ConversionProgram.model (plan f n err))
      (fast_base (ConversionExample.sequence base ops) detail) runtime receiver owned
      client api p q x msg w _ _ (ConversionExample.fast_at base ops f n err x msg w)).
  Qed.

  Lemma wp_ordered n client api p q xs msg :
    fntbl_entry client (impl_client_fast api) -∗ spec Available n None api -∗
    receiver p Source -∗ cstring q msg -∗ runtime (start xs) None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p Source ∗ ∃ y after,
      optional_ref owned (Some y) v ∗ runtime after None ∗
      ⌜Indexed.contents (arrays (observer base)) ListPayload after y = Some xs ∧
        input after = []⌝ }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_conversion Available n None client api p q Source msg (start xs)
      with "Hfn Hapi Hp Hq Hw") as "H".
    destruct (exact_output n ListPayload (start xs) base) as (y & after & Hrun & Hout & He & _).
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists y,after. iEval (rewrite ConversionExample.borrowed Hrun) in "H".
    iDestruct "H" as "[$ $]". iPureIntro. by split.
  Qed.

  Lemma wp_open_error n err client api p q xs msg :
    fntbl_entry client (impl_client_fast api) -∗ spec Available n (Some err) api -∗
    receiver p Source -∗ cstring q msg -∗ runtime (start xs) None -∗
    WP call_pair client p q {{ v, cstring q msg ∗ receiver p Source ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (start xs) (Some (if matches err then Other else err)) }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_conversion Available n (Some err) client api p q Source msg (start xs)
      with "Hfn Hapi Hp Hq Hw") as "H".
    by iEval (rewrite initial_error) in "H".
  Qed.
End Clients.
