From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListSetWrite.

Local Open Scope Z_scope.

Lemma list_bytes_app xs ys : list_bytes (xs ++ ys) = list_bytes xs ++ list_bytes ys.
Proof. induction xs; cbn [app list_bytes]; first done. by rewrite IHxs app_assoc. Qed.

Lemma split_index {A} (xs : list A) i y :
  at_index xs i = Some y -> ∃ pre post, xs = pre ++ y :: post ∧ i = Z.of_nat (length pre).
Proof.
  intros Hindex. have Hlook := at_index_lookup _ _ _ Hindex.
  have Hlen := lookup_lt_Some _ _ _ Hlook. unfold at_index in Hindex.
  destruct (i <? 0)%Z eqn:Hi; first done. apply Z.ltb_ge in Hi.
  exists (take (Z.to_nat i) xs), (drop (S (Z.to_nat i)) xs).
  split; first by rewrite (take_drop_middle _ _ _ Hlook).
  rewrite length_take. lia.
Qed.

Lemma word_after base i :
  base offset{void*}ₗ (i+1) = (base offset{void*}ₗ i) +ₗ 8.
Proof. by rewrite -offset_loc_offset_loc offset_loc_1. Qed.

Section Region.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Memory-domain allocations used by the list are limited by
     PY_SSIZE_T_MAX. The stored byte count in the deletion body is signed. *)
  Definition signed_blocks :=
    ∀ base n, token MemDomain base n -∗ ⌜Z.of_nat n ≤ max_int i64⌝.

  Lemma list_payload_bound base xs cap :
    signed_blocks -> list_slots token base xs cap -∗
      ⌜Z.of_nat (length xs) * 8 ≤ max_int i64⌝.
  Proof.
    iIntros (Hlimit) "Hslots". iDestruct "Hslots" as (data [Hfit Hdata]) "Hblock".
    destruct data as [bytes|]; last by destruct Hdata as [-> _].
    destruct Hdata as [Hsize _]. iDestruct "Hblock" as "([_ Hticket] & _)".
    iDestruct (Hlimit with "Hticket") as %Hlimit'. iPureIntro. lia.
  Qed.

  (* Expose just the suffix of a list allocation. Reassembly permits
     changing the item count while keeping the allocation size fixed. *)
  Lemma list_region base pre xs cap :
    0 < cap -> list_slots token base (pre ++ xs) cap -∗
    ∃ spare, ⌜Z.of_nat (length (list_bytes pre ++ list_bytes xs ++ spare)) = (cap * 8)%Z⌝ ∗
      (base offset{void*}ₗ length pre) ↦ (list_bytes xs ++ spare) ∗
      (∀ ys rest, ⌜length (list_bytes ys ++ rest) = length (list_bytes xs ++ spare)⌝ -∗
        (base offset{void*}ₗ length pre) ↦ (list_bytes ys ++ rest) -∗
        list_slots token base (pre ++ ys) cap).
  Proof.
    iIntros (Hcap) "Hslots". iDestruct "Hslots" as (data [_ Hdata]) "Hblock".
    destruct data as [bytes|]; last by destruct Hdata; lia.
    destruct Hdata as [Hlen [tail ->]].
    rewrite list_bytes_app -app_assoc in Hlen.
    iDestruct "Hblock" as "([%Hbase Hticket] & Hdata)".
    have Hslot : (base +ₗ length (list_bytes pre)) = base offset{void*}ₗ length pre.
    { rewrite list_bytes_length /offset_loc Nat2Z.inj_mul. done. }
    iEval (rewrite list_bytes_app -app_assoc heap_mapsto_app Hslot) in "Hdata".
    iDestruct "Hdata" as "[Hpre Hxs]". iExists tail. iFrame "Hxs". iSplit; first done.
    iIntros (ys rest Hsame) "Hys".
    have Hticket : length (list_bytes (pre ++ ys) ++ rest) =
        length (list_bytes (pre ++ xs) ++ tail).
    { by rewrite !list_bytes_app -!app_assoc !length_app; rewrite !length_app in Hsame; lia. }
    iExists (Some (list_bytes (pre ++ ys) ++ rest)).
    iSplit.
    { iPureIntro.
      have Hlength : Z.of_nat (length (list_bytes (pre ++ ys) ++ rest)) = cap * 8
        by rewrite Hticket list_bytes_app -app_assoc.
      split; [rewrite length_app list_bytes_length in Hlength; lia|by split; last exists rest]. }
    rewrite /= /owned_block /aligned_ticket Hticket. iFrame "Hticket".
    rewrite (list_bytes_app pre ys) -app_assoc (heap_mapsto_app base) Hslot. by iFrame.
  Qed.

  Definition region_bounds base i : iProp Σ :=
    (loc_in_bounds (base offset{void*}ₗ i) 0 ∗
      loc_in_bounds (base offset{void*}ₗ (i+1)) 0)%I.

  Lemma deletion_bounds base pre y post cap :
    list_slots token base (pre ++ y :: post) cap -∗
    region_bounds base (length pre).
  Proof.
    iIntros "Hslots". iDestruct (list_slots_fit with "Hslots") as %Hfit.
    rewrite length_app length_cons in Hfit.
    iDestruct (list_region base pre (y :: post) cap ltac:(lia) with "Hslots") as (spare _) "[Hdata _]".
    iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#B".
    rewrite /region_bounds word_after. iSplit; first by iApply (heap_mapsto_loc_in_bounds_0 with "Hdata").
    iApply (loc_in_bounds_offset with "B"); [done|simpl; unfold addr; lia|].
    rewrite length_app list_bytes_length length_cons. simpl. unfold addr. lia.
  Qed.
End Region.
