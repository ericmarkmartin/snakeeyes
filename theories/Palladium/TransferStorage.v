From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage SequenceProducts Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceClear.
From SnakeEyes.Palladium Require Import ListTransfer.

Section Store.
  Context {A : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (items values : list Id) (op : transfer A) (rs : gmultiset Id).

  Local Lemma take_live w items n :
    items_live w items -> items_live w (take n items).
  Proof.
    intros Hlive y Hy. apply Hlive. rewrite -(take_drop n items). apply elem_of_app. by left.
  Qed.

  Local Lemma drop_live w items n :
    items_live w items -> items_live w (drop n items).
  Proof.
    intros Hlive y Hy. apply Hlive. rewrite -(take_drop n items). apply elem_of_app. by right.
  Qed.

  Lemma transfer_live w items op values :
    items_live w items -> items_live w values ->
    items_live w (transfer_items op items values).
  Proof.
    intros Hitems Hvalues. rewrite transfer_parts. apply append_live; first by apply take_live.
    apply append_live; [done|by apply drop_live].
  Qed.

  Lemma removed_live w items op :
    items_live w items -> items_live w (rev (removed_items op items)).
  Proof.
    intros Hitems. apply reverse_live. destruct op; first by intros y; rewrite elem_of_nil.
    by apply take_live, drop_live.
  Qed.

  (* Snapshot established before the destructive update. Each removed
     occurrence is rooted independently, including duplicate identities.
     A reentrant runtime can use these roots with release_detached. *)
  Theorem transfer_detach γ η w rs x header items op values :
    items_live w values ->
    let updated := transfer_items op items values in
    let removed := rev (removed_items op items) in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η (put_payload w x header (Published ListPayload updated))
      (detached_roots rs removed) ∗
    published γ η x 1 header ListPayload updated ∗ detached_refs γ removed.
  Proof.
    iIntros (Hvalues updated removed) "Hs Hpub".
    iDestruct (published_live with "Hs Hpub") as %Hitems.
    iMod (pin_items _ _ _ _ _ (removed_live _ _ op Hitems) with "Hs") as "[Hs Hrefs]".
    iMod (SequenceStorage.update_payload _ _ _ _ _ _ _ _ (ModifyList items updated)
      (proj2 (full_slots_live _ _) (transfer_live _ _ op _ Hitems Hvalues))
      with "Hs Hpub") as "[Hs Hpub]".
    by iFrame.
  Qed.

  (* This profile defers collection. Returning the temporary roots
     leaves the just-written row intact. *)
  Lemma unpin_items γ η w rs items :
    sequence_store γ η w (detached_roots rs items) -∗ detached_refs γ items ==∗
    sequence_store γ η w rs.
  Proof.
    induction items as [|y rest IH]; iIntros "Hs Hrefs"; first done.
    iDestruct "Hrefs" as "[Hy Hrefs]".
    iMod (release_sequence_root with "Hs Hy") as "Hs".
    iApply (IH with "[Hs] Hrefs").
    have Heq : (detached_roots rs rest ⊎ {[+ y +]}) ∖ {[+ y +]} = detached_roots rs rest
      by multiset_solver.
    by rewrite -Heq.
  Qed.

  Theorem transfer_store γ η w rs x header items op values :
    items_live w values ->
    let updated := transfer_items op items values in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η (put_payload w x header (Published ListPayload updated)) rs ∗
    published γ η x 1 header ListPayload updated.
  Proof.
    iIntros (Hvalues updated) "Hs Hpub".
    iMod (transfer_detach _ _ _ _ _ _ _ op _ Hvalues with "Hs Hpub") as "(Hs & $ & Hrefs)".
    by iApply (unpin_items with "Hs Hrefs").
  Qed.
End Store.
