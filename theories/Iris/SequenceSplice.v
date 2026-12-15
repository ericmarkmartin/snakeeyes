From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage SequenceProducts Slices
  RootDrain SequenceSplice.
From SnakeEyes.Iris Require Import Ownership RootList SequenceStorage.

Section Bulk.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable ops : sequence_effects Id E.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation store := (sequence_store γ η).
  Local Notation cell x h := (published γ η x 1 h ListPayload).
  Implicit Types (g : sequence_world Id) (rs : gmultiset Id) (x : Id)
    (h : sequence_header Id) (xs ys : list Id) (i j : Z).

  (* Transfer each removed edge to its own temporary root before
     overwriting any slot, including repeated or self references. *)
  Lemma detach g rs x h xs i j ys :
    items_live g ys ->
    let saved := rev (segment xs i j) in
    let updated := splice xs i j ys in
    let mid := put_payload g x h (Published ListPayload updated) in
    store g rs -∗ cell x h xs ==∗
    store mid (pinned rs saved) ∗ cell x h updated ∗ list_roots γ saved ∗
      ⌜committed (storage_arrays ops) x g updated mid⌝.
  Proof.
    iIntros (Hys saved updated mid) "Hs Hd".
    iDestruct (published_live with "Hs Hd") as %Hxs.
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    have Hnew := spliced_live g xs i j ys Hxs Hys.
    have Hsaved := removed_live g xs i j Hxs.
    iDestruct "Hs" as "(%Hok & Hs & Hmap)".
    iMod (acquire_list_roots γ _ rs saved with "Hs") as "[Hs $]"; first by apply Forall_forall.
    iMod (SequenceStorage.update_payload γ η _ (pinned rs saved) _ _ _ _
      (ModifyList xs updated) (proj2 (full_slots_live _ _) Hnew)
      with "[Hs Hmap] Hd") as "[$ $]"; first by iFrame.
    iModIntro. iPureIntro. exact (commit_published ops _ _ _ _ _ Hrow Hnew).
  Qed.
End Bulk.
