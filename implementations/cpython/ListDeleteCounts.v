From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListReverseApi.

Local Open Scope Z_scope.

Section Counts.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x y : Id) (header : sequence_header Id)
    (pre post : list Id) (roots : gmultiset Id).

  Lemma incoming_remove h x y header pre post :
    object_at h x (list_record header (pre ++ y :: post)) ->
    let after := <[x := Some (list_record header (pre ++ post))]> h in
    graph_incoming h = graph_incoming after ⊎ {[+ y +]}.
  Proof.
    intros Hx after.
    have Hafter : object_at after x (list_record header (pre ++ post))
      by rewrite /object_at /after lookup_insert_eq.
    rewrite -(incoming_append _ _ y _ _ Hafter) /after insert_insert_eq.
    symmetry. apply (incoming_reorder _ _ _ _ _ Hx).
    rewrite -app_assoc. apply Permutation_app_head, Permutation_cons_append.
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* The displaced edge becomes a root without touching the physical
     count. This works for an arbitrary position including a self-edge. *)
  Lemma transfer_remove h roots x y header pre post :
    object_at h x (list_record header (pre ++ y :: post)) ->
    let after := <[x := Some (list_record header (pre ++ post))]> h in
    counts h roots -∗ upper_words ptr h -∗
    counts after (roots ⊎ {[+ y +]}) ∗ upper_words ptr after.
  Proof.
    intros Hx after. have Hin := incoming_remove _ _ _ _ _ _ Hx.
    have Hcounts : ∀ z d, count_cell ptr (λ _, outside) h roots z d =
      count_cell ptr (λ _, outside) after (roots ⊎ {[+ y +]}) z d.
    { intros z [d|]; last done.
      rewrite /count_cell /external_count /after Hin !multiplicity_disj_union.
      replace (outside z + (multiplicity z (graph_incoming after) + multiplicity z {[+ y +]}) +
        multiplicity z roots)%nat with
        (outside z + multiplicity z (graph_incoming after) +
         (multiplicity z roots + multiplicity z {[+ y +]}))%nat by lia. done. }
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x _ Hx) (big_sepM_delete (upper_cell ptr) h x _ Hx).
    iIntros "[Hx Hrest] [Hhi Hothers]".
    rewrite /after !big_sepM_insert_delete. iSplitL "Hx Hrest".
    - iSplitL "Hx"; first by rewrite -Hcounts.
      iApply (big_sepM_mono with "Hrest"). intros z d Hz. by rewrite Hcounts.
    - by iFrame.
  Qed.
End Counts.

Section State.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).

  Definition deletion_state w x header items : iProp Σ :=
    (∃ roots, ⌜residents_live resident w⌝ ∗ sequence_store γ η w roots ∗
      physical_counts ptr (λ _, outside) (sequence_heap w) roots ∗
      upper_words ptr (sequence_heap w) ∗ published γ η x 1 header ListPayload items ∗
      other_lists token γ η ptr w x)%I.

  Lemma restore_deletion w x header items pool err :
    deletion_state w x header items -∗ stored_list token ptr x header items -∗
    reserve pool err -∗ runtime w err.
  Proof.
    iIntros "Hstate Hentry Hreserve".
    iDestruct "Hstate" as (roots Hlive) "(Hseq & Hcounts & Hupper & Hpub & Hrest)".
    iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
    iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hentry Hrest") as "Hrows".
    iExists roots, pool. by iFrame.
  Qed.

  Lemma commit_deletion w x header pre y post pool :
    let mid := put_payload w x header (Published ListPayload (pre ++ post)) in
    deletion_state w x header (pre ++ y :: post) -∗
    stored_list token ptr x header (pre ++ post) -∗ reserve pool None ==∗
    runtime mid None ∗ root γ y ∗ ⌜committed (storage_arrays effects) x w (pre ++ post) mid⌝.
  Proof.
    iIntros (mid) "Hstate Hentry Hreserve".
    iDestruct "Hstate" as (roots Hlive) "(Hseq & Hcounts & Hupper & Hpub & Hrest)".
    iAssert (⌜object_at (sequence_heap w) x (list_record header (pre ++ y :: post))⌝)%I as %Hx.
    { iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
      iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct (transfer_remove _ _ _ _ _ _ _ _ _ Hx with "Hcounts Hupper") as "[Hcounts Hupper]".
    iMod (remove_list effects _ _ _ _ _ _ pre y post with "Hseq Hpub") as "(Hseq & Hpub & $ & $)".
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iExists (roots ⊎ {[+ y +]}), pool.
    iSplit; first by iPureIntro; apply residents_put. by iFrame.
  Qed.
End State.
