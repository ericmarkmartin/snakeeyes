From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage SnapshotRetirement.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Contract Realization.

Section Retirement.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation store := (sequence_store γ η).

  (* The full payload share includes the graph permission. Outstanding
     structural borrows must have been returned before this update. *)
  Lemma retire_store g rs x h phase :
    x ∉ rs -> no_incoming (sequence_heap g) x ->
    store g rs -∗ payload_fact γ η x 1 h phase ==∗
    store (retire g x) rs ∗ retired γ x.
  Proof.
    iIntros (Hfree Hiso) "(%Hok & Hs & Hmap) [Hx Hd]".
    iMod (object_retire γ _ _ _ _ Hfree Hiso with "Hs Hx") as "[Hs $]".
    iMod (ghost_map_delete with "Hmap Hd") as "Hmap".
    iModIntro. rewrite /sequence_store /retire /=. iFrame. iPureIntro.
    by apply consistent_after.
  Qed.

  (* The tombstone remains usable in subsequent worlds. Neither a root
     nor a row of either sequence family can return at this identity. *)
  Lemma retired_payload_absent g rs x :
    store g rs -∗ retired γ x -∗
    ⌜x ∉ rs /\ ~ live (sequence_heap g) x /\ payloads g !! x = None⌝.
  Proof.
    iIntros "(%Hok & Hs & _) Hdead".
    iDestruct (retired_absent with "Hs Hdead") as %[_ Hdead].
    iDestruct "Hs" as "(_ & %Hlive & _)". iPureIntro.
    split; first by intros Hin; apply Hdead,Hlive.
    split; first done. destruct (payloads g !! x) as [[h p]|] eqn:Hrow; last done.
    exfalso. apply Hdead. exists (sequence_record h p). by apply Hok.
  Qed.

  (* Split a structural loan, promote it and return it to the owner.
     The new external root is independent of both halves of the loan. *)
  Lemma keep_index {E} (ops : sequence_effects Id E) g rs x q h k xs n y :
    at_index xs n = Some y ->
    store g rs -∗ published γ η x q h k xs ==∗
    store g (rs ⊎ {[+ y +]}) ∗ published γ η x q h k xs ∗ root γ y ∗
    ⌜array_read (storage_arrays ops) xs g n (Returned y) g⌝.
  Proof.
    iIntros (Hi) "Hs Hpub".
    iDestruct (borrow_index _ _ _ _ _ _ _ _ _ Hi with "Hpub") as "[Hpart Hloan]".
    iMod (promote_borrow ops _ _ _ _ _ _ _ _ _ with "Hs Hloan") as "($ & Hloan & $)".
    iDestruct (return_borrow _ _ _ _ _ _ _ _ _ _ with "Hpart Hloan") as "[Hpub _]".
    iEval (rewrite Qp.div_2) in "Hpub". iFrame. iModIntro. iPureIntro. by apply ReadHit.
  Qed.

  Definition retire_entry : binding Σ Id unit.
  Proof.
    refine {| run := λ x Φ, (∃ g rs h phase,
      ⌜x ∉ rs⌝ ∗ ⌜no_incoming (sequence_heap g) x⌝ ∗
      store g rs ∗ payload_fact γ η x 1 h phase ∗
      (store (retire g x) rs -∗ retired γ x -∗ Φ tt))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (g rs h phase Hfree Hiso) "(Hs & Hd & H)".
    iExists g,rs,h,phase. iFrame. do 2 (iSplit; first done).
    iIntros "Hs Hdead". iApply "Hk". by iApply ("H" with "Hs Hdead").
  Defined.

  Lemma realize_retire : realizable retire_entry.
  Proof.
    iIntros (x Φ) "H". iDestruct "H" as (g rs h phase Hfree Hiso) "(Hs & Hd & Hk)".
    iMod (retire_store g rs x h phase Hfree Hiso with "Hs Hd") as "[Hs Hdead]".
    iModIntro. iExists tt. by iApply ("Hk" with "Hs Hdead").
  Qed.
End Retirement.
