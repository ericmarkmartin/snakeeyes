From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage GraphCollection
  SnapshotRetirement LastRoot.
From SnakeEyes.Iris Require Import Ownership SequenceStorage QueueSchedule
  GraphCollection GraphReclaim GraphList.

Section Lists.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state_at := (managed cfg γ η δ ζ).

  (* A separately owned ordinary object record has no row to remove.
     Its graph identity still becomes a tombstone. *)
  Lemma retire_plain w rs err x d :
    payloads (graph w) !! x = None -> disposable cfg w rs err x ->
    state_at w rs err -∗ object_fact γ x 1 d ==∗
    state_at (reclaim w x) rs err ∗ retired γ x.
  Proof.
    iIntros (Habs [Hpriv [Hfree Hno]]) "[(%Hsafe & Hw & ((%Hok & Hs & Hmap) & Hq) & He) Hr] Hd".
    iDestruct (object_lookup with "Hs Hd") as %Hx.
    iMod (object_retire _ _ _ _ _ Hfree Hno with "Hs Hd") as "[Hs $]".
    iMod (ghost_var_update (reclaim w x) with "Hw") as "Hw".
    have Hsafe' := safe_reclaim cfg w x Hsafe Hpriv (ex_intro _ _ Hx).
    have Hok' := consistent_after _ x Hok.
    have Hsame : delete x (payloads (graph w)) = payloads (graph w).
    { apply map_eq. intros y. destruct (decide (x = y)) as [<-|Hne].
      - by rewrite lookup_delete_eq.
      - by rewrite lookup_delete_ne. }
    iModIntro. iSplitL "Hw Hs Hmap Hq He".
    - rewrite /managed /count /queue /sequence_store.
      iFrame "Hw Hq He". iSplit; first done. iSplit; first done.
      iFrame "Hs". by rewrite /reclaim /retire /= Hsame.
    - by rewrite /rows /reclaim /retire /= Hsame.
  Qed.

  Lemma retire_last w rs x d :
    private cfg x -> payloads (graph w) !! x = None ->
    unheld (heap w) (total rs (retained w) (waiting w)) x ->
    state_at w rs None -∗ object_fact γ x 1 d ==∗
    state_at (reclaim w x) rs None ∗ retired γ x.
  Proof.
    intros Hpriv Habs [Hfree Hno]. apply retire_plain; first done.
    split; first done. split; first done. intros y v _. apply Hno.
  Qed.
End Lists.
