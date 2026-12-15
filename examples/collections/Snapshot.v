From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed Collections
  SequenceStorage SequenceProducts GraphTuple HintExample ArrayDrainExample ArraySchedule
  GraphCollection GraphCollectionAPI Remainder SnapshotIndex GraphIndex.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Array Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Local Notation state := (queue_state Id).
  Local Notation src := (source_id cfg).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable input receiver owned : loc -> Id -> iProp Σ.
  Variable address : state -> Id -> loc.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Local Notation m := (GraphCollectionAPI.model cfg base f n).
  Local Notation make_spec := (collect_spec m runtime input owned SequenceList).
  Local Notation get_spec := (array_read_spec (storage cfg) runtime receiver owned
    (λ w, Objects.live (GraphCollection.heap w)) address ListStrong).
  Local Notation reply := (evaluate cfg reserve f n).

  Lemma wp_snapshot_exact client make get drop p i index w :
    val_to_Z i ssize_t = Some index -> safe cfg w ->
    fntbl_entry client (impl_client_snapshot_at get make drop) -∗
    make_spec make -∗ get_spec get -∗ decref_spec runtime owned inert drop -∗
    object_loan receiver owned wp_if_precond -∗ input p src -∗ runtime w None -∗
    WP call_index client p i {{ v, input p src ∗
      new_ref_result runtime owned (reply w index).1 (reply w index).2 v }}.
  Proof.
    iIntros (Hi Hsafe) "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    have [Hready Hstep] := computed cfg reserve f n base w index Hsafe.
    iPoseProof (wp_snapshot_at_client m runtime input receiver owned (λ w, Objects.live (GraphCollection.heap w))
      address inert client make get drop p src i index w Hi Hready
      with "Hfn Hmake Hget Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out last Hout) "H". by apply Hstep in Hout as [-> ->].
  Qed.

  Lemma wp_snapshot_hit client make get drop p i index w x mid y :
    val_to_Z i ssize_t = Some index -> safe cfg w ->
    convert cfg f n ListPayload w = (Returned x,mid) ->
    at_index (waiting w) index = Some y ->
    fntbl_entry client (impl_client_snapshot_at get make drop) -∗
    make_spec make -∗ get_spec get -∗ decref_spec runtime owned inert drop -∗
    object_loan receiver owned wp_if_precond -∗ input p src -∗ runtime w None -∗
    WP call_index client p i {{ v, input p src ∗ optional_ref owned (Some y) v ∗
      runtime mid None ∗ ⌜contents (storage cfg) ListPayload mid x = Some (waiting w)⌝ }}.
  Proof.
    iIntros (Hi Hsafe Hstep Hhit) "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iPoseProof (wp_snapshot_exact client make get drop p i index w Hi Hsafe
      with "Hfn Hmake Hget Hdrop Hloan Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iEval (rewrite /evaluate Hstep Hhit) in "H". iDestruct "H" as "[$ $]".
    iPureIntro. exact (proj1 (GraphCollection.result cfg w f n ListPayload x mid Hstep)).
  Qed.

  Lemma wp_snapshot_miss client make get drop p i index w x mid :
    val_to_Z i ssize_t = Some index -> safe cfg w ->
    convert cfg f n ListPayload w = (Returned x,mid) ->
    at_index (waiting w) index = None ->
    fntbl_entry client (impl_client_snapshot_at get make drop) -∗
    make_spec make -∗ get_spec get -∗ decref_spec runtime owned inert drop -∗
    object_loan receiver owned wp_if_precond -∗ input p src -∗ runtime w None -∗
    WP call_index client p i {{ v, input p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime mid (Some (index_id reserve)) }}.
  Proof.
    iIntros (Hi Hsafe Hstep Hmiss) "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iPoseProof (wp_snapshot_exact client make get drop p i index w Hi Hsafe
      with "Hfn Hmake Hget Hdrop Hloan Hp Hw") as "H".
    by iEval (rewrite /evaluate Hstep Hmiss) in "H".
  Qed.

  Lemma wp_snapshot_stopped client make get drop p i index w e last :
    val_to_Z i ssize_t = Some index -> safe cfg w ->
    convert cfg f n ListPayload w = (Raised e,last) ->
    fntbl_entry client (impl_client_snapshot_at get make drop) -∗
    make_spec make -∗ get_spec get -∗ decref_spec runtime owned inert drop -∗
    object_loan receiver owned wp_if_precond -∗ input p src -∗ runtime w None -∗
    WP call_index client p i {{ v, input p src ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime last (Some e) }}.
  Proof.
    iIntros (Hi Hsafe Hstep) "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iPoseProof (wp_snapshot_exact client make get drop p i index w Hi Hsafe
      with "Hfn Hmake Hget Hdrop Hloan Hp Hw") as "H".
    by iEval (rewrite /evaluate Hstep) in "H".
  Qed.
End Clients.
