From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  SequenceIterator SequenceStorage SequenceProducts HintExample ArrayDrainExample
  ArraySchedule QueueSchedule GraphCollection GraphCollectionAPI Remainder.
From SnakeEyes.Iris Require Import ReuseInput.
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

  Lemma wp_remaining client make use drop p w :
    let answer := once cfg f n w in
    safe cfg w ->
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    contract TuplePayload make -∗ contract ListPayload use -∗
    decref_spec runtime owned inert drop -∗ owned_test owned wp_if_precond -∗
    receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗
      new_ref_result runtime owned answer.1 answer.2 v }}.
  Proof.
    iIntros (answer Hsafe) "Hfn Htuple Hlist Hdrop Htest Hp Hw".
    iPoseProof (wp_remaining_client m runtime receiver owned inert
      client make use drop p src w with "Hfn Htuple Hlist Hdrop Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    by apply (computed cfg base f n w Hsafe) in Hstep as [-> ->].
  Qed.

  Lemma wp_two_slots client make use drop p w y z later :
    safe cfg w -> spare w = y :: z :: later ->
    forecast f n TuplePayload (length (waiting w)) = None ->
    forecast f n ListPayload 0%nat = None ->
    let mid := committed cfg w TuplePayload y (z :: later) in
    let last := committed cfg mid ListPayload z later in
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    contract TuplePayload make -∗ contract ListPayload use -∗
    decref_spec runtime owned inert drop -∗ owned_test owned wp_if_precond -∗
    receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ optional_ref owned (Some z) v ∗
      runtime last None ∗ ⌜y ≠ z ∧
        contents (storage cfg) TuplePayload last y = Some (waiting w) ∧
        contents (storage cfg) ListPayload last z = Some []⌝ }}.
  Proof.
    iIntros (Hsafe Hslots Htuple Hlist mid last) "Hfn Hmake Huse Hdrop Htest Hp Hw".
    iPoseProof (wp_remaining client make use drop p w Hsafe
      with "Hfn Hmake Huse Hdrop Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite (two_slots cfg f n w y z later Hslots Htuple Hlist)) in "H".
    iDestruct "H" as "[$ $]". iPureIntro. exact (snapshots cfg w y z later Hsafe Hslots).
  Qed.

  Lemma wp_one_slot client make use drop p w y :
    safe cfg w -> spare w = [y] ->
    forecast f n TuplePayload (length (waiting w)) = None ->
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    contract TuplePayload make -∗ contract ListPayload use -∗
    decref_spec runtime owned inert drop -∗ owned_test owned wp_if_precond -∗
    receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (committed cfg w TuplePayload y []) (Some (memory cfg)) }}.
  Proof.
    iIntros (Hsafe Hslots Htuple) "Hfn Hmake Huse Hdrop Htest Hp Hw".
    iPoseProof (wp_remaining client make use drop p w Hsafe
      with "Hfn Hmake Huse Hdrop Htest Hp Hw") as "H".
    by iEval (rewrite (one_slot cfg f n w y Hslots Htuple)) in "H".
  Qed.

  Lemma wp_first_error client make use drop p w e after :
    safe cfg w -> convert cfg f n TuplePayload w = (Raised e,after) ->
    fntbl_entry client (impl_client_remaining_list use make drop) -∗
    contract TuplePayload make -∗ contract ListPayload use -∗
    decref_spec runtime owned inert drop -∗ owned_test owned wp_if_precond -∗
    receiver p src -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime after (Some e) }}.
  Proof.
    iIntros (Hsafe Herror) "Hfn Hmake Huse Hdrop Htest Hp Hw".
    iPoseProof (wp_remaining client make use drop p w Hsafe
      with "Hfn Hmake Huse Hdrop Htest Hp Hw") as "H".
    by iEval (rewrite (first_error cfg f n w e after Herror)) in "H".
  Qed.
End Clients.
