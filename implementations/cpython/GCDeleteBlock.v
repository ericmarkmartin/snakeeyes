From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import SequenceCheck GCPreHeader GCLinks GCLinkFrame
  GCDeleteFrame.

Local Open Scope Z_scope.

(* Managed dict and weakref words, if any, precede the two GC links.
   Inline values follow the object and belong to the payload here. *)
Definition managed_extent flags := if feature flags 24 then 16%nat else 0%nat.

Lemma base_to_head p flags :
  feature flags 16384 = true ->
  storage_base p flags +ₗ managed_extent flags = gc_head p.
Proof.
  intros Hgc. rewrite /storage_base /managed_extent /preheader_size Hgc /gc_head.
  rewrite !offset_loc_sz1; try done. rewrite shift_loc_assoc.
  by destruct (feature flags 24).
Qed.

Lemma after_gc_header p : gc_head p +ₗ 16 = p.
Proof. rewrite /gc_head offset_loc_sz1; last done. by rewrite shift_loc_assoc shift_loc_0. Qed.

Section Reclaim.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Full ownership of all bytes outside the two links and the type
     pointer. The ticket fixes the exact start, domain and extent. *)
  Definition teardown p flags : iProp Σ :=
    (∃ prefix count data : val,
       ⌜length prefix = managed_extent flags ∧ length count = 8%nat⌝ ∗
       storage_base p flags ↦ prefix ∗ p ↦ count ∗ (p +ₗ 16) ↦ data ∗
       token ObjectDomain (storage_base p flags) (managed_extent flags + 32 + length data)%nat)%I.

  Lemma teardown_bounds p flags :
    teardown p flags -∗ loc_in_bounds (storage_base p flags) 0.
  Proof.
    iIntros "H". iDestruct "H" as (prefix count data _) "(Hprefix & _)".
    iDestruct (heap_mapsto_loc_in_bounds with "Hprefix") as "Hb".
    iApply (loc_in_bounds_shorten with "Hb"). lia.
  Qed.

  Lemma reclaim p ty flags next prev :
    feature flags 16384 = true ->
    teardown p flags -∗ delete_type p ty -∗
    link_cell (gc_head p) NextLink next -∗ link_cell (gc_head p) PreviousLink prev -∗
    ∃ data, owned_block token ObjectDomain (storage_base p flags) data.
  Proof.
    iIntros (Hgc) "Hblock (_ & _ & Htype) (_ & _ & Hnext) (_ & _ & Hprev)".
    iDestruct "Hblock" as (prefix count data [Hprefix Hcount]) "(Hpre & Hcnt & Hdata & Hticket)".
    iDestruct "Hnext" as (v [Hv _]) "Hnext". iDestruct "Hprev" as (u [Hu _]) "Hprev".
    have Hnext : length v = 8%nat := val_to_Z_length _ _ _ Hv.
    have Hprev : length u = 8%nat := val_to_Z_length _ _ _ Hu.
    have Htype : length (val_of_loc ty) = 8%nat := val_of_loc_n_length _ _.
    iExists (prefix ++ v ++ u ++ count ++ val_of_loc ty ++ data).
    iSplitL "Hticket".
    - rewrite !length_app Hprefix Hnext Hprev Hcount Htype.
      replace (managed_extent flags + (8 + (8 + (8 + (8 + length data)))))%nat
        with (managed_extent flags + 32 + length data)%nat by lia. done.
    - rewrite !heap_mapsto_app Hprefix (base_to_head _ _ Hgc) Hnext Hprev Hcount Htype.
      iEval (rewrite link_address_next) in "Hnext".
      iEval (rewrite link_address_previous) in "Hprev".
      have Hstart : gc_head p +ₗ 8%nat +ₗ 8%nat = p.
      { rewrite shift_loc_assoc. apply after_gc_header. }
      rewrite Hstart shift_loc_assoc. by iFrame.
  Qed.
End Reclaim.
