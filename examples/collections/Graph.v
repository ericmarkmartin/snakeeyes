From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  SequenceIterator SequenceStorage SequenceProducts HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection GraphCollectionAPI.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Computed.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Local Notation src := (source_id cfg).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation m := (model cfg base f n).
  Local Notation contract k := (collect_spec m runtime receiver owned (sequence_op k)).

  Lemma wp_graph k client api p w :
    let answer := convert cfg f n k w in
    safe cfg w ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    contract k api -∗ receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗
      new_ref_result runtime owned answer.1 answer.2 v }}.
  Proof.
    intros answer Hsafe.
    exact (wp_collect_at m runtime receiver owned (sequence_op k) client api p src w
      _ _ ltac:(by destruct k) (conversion cfg base f n k w Hsafe)).
  Qed.

  Lemma wp_committed k client api p w y later :
    safe cfg w -> spare w = y :: later ->
    forecast f n k (length (waiting w)) = None ->
    let after := committed cfg w k y later in
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    contract k api -∗ receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ optional_ref owned (Some y) v ∗
      runtime after None ∗ ⌜y ≠ src ∧ safe cfg after ∧
        contents (storage cfg) k after y = Some (waiting w)⌝ }}.
  Proof.
    iIntros (Hsafe Hspare Hforecast after) "Hfn Hapi Hp Hw".
    iPoseProof (wp_graph k client api p w Hsafe with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite /convert Hspare Hforecast) in "H". iDestruct "H" as "[$ $]".
    iPureIntro. split.
    - exact (distinct_from_live w y src (GraphCollection.fresh cfg w y later Hsafe Hspare)
        (source_live cfg w Hsafe)).
    - split; [by apply safe_commit|apply contents_output].
  Qed.

  Lemma wp_interrupted k client api p w y later e :
    safe cfg w -> spare w = y :: later ->
    forecast f n k (length (waiting w)) = Some e ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    contract k api -∗ receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (cancelled w f n k) (Some (report cfg e)) }}.
  Proof.
    iIntros (Hsafe Hspare Hforecast) "Hfn Hapi Hp Hw".
    iPoseProof (wp_graph k client api p w Hsafe with "Hfn Hapi Hp Hw") as "H".
    by iEval (rewrite /convert Hspare Hforecast) in "H".
  Qed.

  Lemma wp_exhausted k client api p w :
    safe cfg w -> spare w = [] ->
    fntbl_entry client (collect_client (sequence_op k) api) -∗
    contract k api -∗ receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime w (Some (memory cfg)) }}.
  Proof.
    iIntros (Hsafe Hspare) "Hfn Hapi Hp Hw".
    iPoseProof (wp_graph k client api p w Hsafe with "Hfn Hapi Hp Hw") as "H".
    by iEval (rewrite /convert Hspare) in "H".
  Qed.
End Clients.
