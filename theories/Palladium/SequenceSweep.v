From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Collection Tracing SequenceStorage.
From SnakeEyes.Palladium Require Import SequenceImport.

(* A collector boundary can reclaim storage owners as well as the
   objects referenced by their slots. Require exclusive permissions
   only for records and rows that the sweep will reclaim. *)
Section Sweep.
  Context `{Countable Id}.
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id).

  Definition dead_rows w rs :=
    filter (λ entry, entry.1 ∉ mark (sequence_heap w) rs) (payloads w).

  Definition sweep_sequences w rs :=
    SequenceWorld (sweep (sequence_heap w) rs) (payloads w ∖ dead_rows w rs).

  Lemma swept_row w rs x row :
    payloads (sweep_sequences w rs) !! x = Some row <->
    payloads w !! x = Some row ∧ x ∈ mark (sequence_heap w) rs.
  Proof.
    rewrite /sweep_sequences /dead_rows /= lookup_difference_Some map_lookup_filter_None.
    split.
    - intros [Hx [Hnone|Hkeep]]; first congruence.
      split; first done. apply dec_stable. by apply (Hkeep row).
    - intros [Hx Hmark]. split; first done. right. intros middle _ Hbad. by apply Hbad.
  Qed.

  Lemma swept_consistent w rs :
    consistent w -> consistent (sweep_sequences w rs).
  Proof.
    intros Hvalid x header phase Hrow. apply swept_row in Hrow as [Hx Hmark].
    apply sweep_record. split; [by eapply Hvalid|done].
  Qed.

  Lemma swept_row_exact w rs x row :
    heap_closed (sequence_heap w) -> rooted (sequence_heap w) rs ->
    (payloads (sweep_sequences w rs) !! x = Some row <->
      payloads w !! x = Some row ∧ reaches (sequence_heap w) rs x).
  Proof. intros Hclosed Hrs. by rewrite swept_row (mark_exact _ _ Hclosed Hrs). Qed.

  Lemma swept_partition w rs :
    dead_rows w rs ##ₘ payloads (sweep_sequences w rs) ∧
    payloads w = dead_rows w rs ∪ payloads (sweep_sequences w rs).
  Proof.
    rewrite /sweep_sequences /=. split.
    - by apply map_disjoint_difference_r1.
    - symmetry. apply map_difference_union, map_filter_subseteq.
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (η : gname).

  Definition candidate_permissions γ η w rs : iProp Σ :=
    (group_facts γ (candidates (sequence_heap w) rs) ∗
      [∗ map] x ↦ entry ∈ dead_rows w rs, x ↪[η] entry)%I.

  Lemma snapshot_partition γ η w rs :
    sequence_snapshot γ η w ⊣⊢ candidate_permissions γ η w rs ∗
      sequence_snapshot γ η (sweep_sequences w rs).
  Proof.
    destruct (sweep_partition (sequence_heap w) rs) as [Hsplit Hrecords].
    destruct (swept_partition w rs) as [Hdisjoint Hrows].
    rewrite /sequence_snapshot /candidate_permissions /payload_permissions /group_facts.
    rewrite Hrecords Hrows !big_sepM_union //.
    iSplit; by iIntros "[[$ $] [$ $]]".
  Qed.

  Lemma collect_sequences γ η w rs :
    sequence_store γ η w rs -∗ candidate_permissions γ η w rs ==∗
      sequence_store γ η (sweep_sequences w rs) rs ∗
      retired_facts γ (candidates (sequence_heap w) rs).
  Proof.
    iIntros "(%Hvalid & Hs & Ha) [Hfacts Hrows]".
    iMod (trace_collect with "Hs Hfacts") as "(Hs & Hretired & _)".
    iMod (ghost_map_delete_big _ with "Ha Hrows") as "Ha".
    iModIntro. iFrame "Hretired". rewrite /sequence_store. iFrame "Hs Ha".
    by iPureIntro; apply swept_consistent.
  Qed.

  Theorem sweep_snapshot γ η w rs :
    sequence_store γ η w rs -∗ sequence_snapshot γ η w ==∗
      sequence_store γ η (sweep_sequences w rs) rs ∗
      sequence_snapshot γ η (sweep_sequences w rs) ∗
      retired_facts γ (candidates (sequence_heap w) rs).
  Proof.
    iIntros "Hs Hsnapshot".
    iEval (rewrite (snapshot_partition _ _ _ rs)) in "Hsnapshot".
    iDestruct "Hsnapshot" as "[Hdead $]". iApply (collect_sequences with "Hs Hdead").
  Qed.
End Sweep.
