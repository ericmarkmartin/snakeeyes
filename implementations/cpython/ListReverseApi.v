From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Status Mutation.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListReverse.

Local Open Scope Z_scope.

Section Reorder.
  Context `{Countable Id}.
  Implicit Types (h : object_heap Id) (x : Id) (header : sequence_header Id)
    (items ys : list Id).

  Lemma incoming_reorder h x header items ys :
    object_at h x (list_record header items) -> items ≡ₚ ys ->
    graph_incoming (<[x := Some (list_record header ys)]> h) = graph_incoming h.
  Proof.
    intros Hx Hperm.
    rewrite (incoming_existing _ x (list_record header ys) (lookup_insert_eq _ _ _))
      delete_insert_eq (incoming_existing _ _ _ Hx) !list_record_edges /=.
    by rewrite !list_to_set_disj_app (list_to_set_disj_perm items ys Hperm).
  Qed.

  Context `{!refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Local Notation counts := (physical_counts ptr (λ _, outside)).

  (* Reordering the strong references preserves all incoming
     multiplicities, including duplicate elements and self-loops. *)
  Lemma transfer_reorder h roots x header items ys :
    object_at h x (list_record header items) -> items ≡ₚ ys ->
    let after := <[x := Some (list_record header ys)]> h in
    counts h roots -∗ upper_words ptr h -∗ counts after roots ∗ upper_words ptr after.
  Proof.
    intros Hx Hperm after. have Hin := incoming_reorder _ _ _ _ _ Hx Hperm.
    have Hcounts : ∀ z d, count_cell ptr (λ _, outside) h roots z d =
      count_cell ptr (λ _, outside) after roots z d.
    { intros z [d|]; last done. by rewrite /count_cell /external_count /after Hin. }
    rewrite /physical_counts /upper_words.
    rewrite (big_sepM_delete _ h x _ Hx) (big_sepM_delete (upper_cell ptr) h x _ Hx).
    iIntros "[Hx Hrest] [Hhi Hothers]".
    rewrite /after !big_sepM_insert_delete. iSplitL "Hx Hrest".
    - iSplitL "Hx"; first by rewrite -Hcounts.
      iApply (big_sepM_mono with "Hrest"). intros z d Hz. by rewrite Hcounts.
    - by iFrame.
  Qed.
End Reorder.

Section ListAPI.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable sort_effect : Id -> sequence_world Id -> api_result unit loc -> sequence_world Id -> Prop.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).

  Theorem wp_PyList_Reverse env slice api :
    reverse_entries env slice api -∗ order_spec runtime receiver arrays sort_effect ReverseList api.
  Proof.
    iIntros "#Hentries !>" (p x items w Hitems) "Hp Hw".
    iDestruct "Hw" as (roots pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    have Hsize : Z.of_nat (length items) = Z.of_nat (length (ptr <$> items)) by rewrite length_fmap.
    iPoseProof (wp_PyList_Reverse_allocated token env slice api (ptr x)
      (ptr (sequence_class header)) flags base (ptr <$> items) (length items) cap Hflag Hsize
      with "Hentries Htype Hflags Hheader Hslots") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall").
    iIntros (v) "(%Hv & Htype & Hflags & Hheader & Hslots)".
    iDestruct (transfer_reorder _ _ _ _ _ _ _ _ Hx (Permutation_rev items)
      with "Hcounts Hupper") as "[Hcounts Hupper]".
    iMod (reverse_list effects sort_effect with "Hseq Hpub") as "(Hseq & Hpub & %Hreverse)".
    iAssert (stored_list token ptr x header (rev items)) with "[Htype Hflags Hheader Hslots]"
      as "Hentry".
    { iExists base, cap, flags. rewrite length_rev.
      have Hrev : ptr <$> rev items = rev (ptr <$> items) by apply map_rev.
      rewrite Hrev. by iFrame. }
    iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
    iModIntro. iFrame "Hp". iExists (Returned tt), (put_payload w x header
      (Published ListPayload (rev items))). iSplit; first done. iSplit; first done.
    iExists roots, pool. iSplit; first by iPureIntro; apply residents_put. by iFrame.
  Qed.
End ListAPI.
