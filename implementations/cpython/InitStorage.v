From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import GCHeader GCReference MemoryGC InitVar.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition header_bytes n := Z.to_nat (header c_target n).

Lemma extent_minimum l n data :
  plain_fits c_target l n -> raw_extent l n ≤ Z.of_nat (length (data : val)) ->
  (header_bytes n ≤ length data)%nat.
Proof.
  intros Hfit Hlen. destruct (plain_capacity _ _ _ Hfit) as [Hhead _].
  rewrite /header_bytes. lia.
Qed.

Lemma next_word_aligned p : has_layout_loc p void* -> has_layout_loc (p +ₗ 8) void*.
Proof. intros Hp. apply (has_layout_loc_ly_mult_offset p void* 1); [by exists 1|exact Hp]. Qed.

Section Storage.
  Context `{!refinedcG Σ}.

  Lemma split_word p (data : val) :
    (8 ≤ length data)%nat -> has_layout_loc p void* ->
    p ↦ data -∗ p ↦|void*| ∗ (p +ₗ 8) ↦ drop 8 data.
  Proof.
    iIntros (Hlen Hp) "Hdata".
    have Htake : length (take 8 data) = 8%nat by rewrite length_take; lia.
    iAssert (p ↦ (take 8 data ++ drop 8 data))%I with "[Hdata]" as "Hdata"; first by rewrite take_drop.
    iEval (rewrite heap_mapsto_app Htake) in "Hdata".
    iDestruct "Hdata" as "[Hword $]". iExists (take 8 data). by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition instance_bytes p n (data : val) :=
    (token ObjectDomain p (header_bytes n + length data)%nat ∗
      (p +ₗ header c_target n) ↦ data)%I.

  (* Split the exact input block. No rounding or equality of the
     input extent to the minimum class size is required. *)
  Lemma open_instance p n data :
    (header_bytes n ≤ length data)%nat ->
    owned_block (aligned_ticket token) ObjectDomain p data -∗
    blank_header p n ∗ instance_bytes p n (payload c_target n data).
  Proof.
    iIntros (Hlen) "[[%Hp Hticket] Hdata]".
    have H16 : (16 ≤ length data)%nat.
    { destruct n; [change (24 ≤ length data)%nat in Hlen|change (16 ≤ length data)%nat in Hlen]; lia. }
    have Hp8 := next_word_aligned p Hp.
    iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
    iAssert (loc_in_bounds p 16) as "#H16"; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iDestruct (split_word p data ltac:(lia) Hp with "Hdata") as "[Hcount Hdata]".
    iDestruct (split_word _ (drop 8 data) ltac:(rewrite length_drop; lia) Hp8 with "Hdata") as "[Htype Hdata]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hdata".
    rewrite /instance_bytes /payload -/(header_bytes n).
    rewrite length_drop.
    replace (header_bytes n + (length data - header_bytes n))%nat with (length data) by lia.
    iFrame "Hticket". rewrite /blank_header /type_space /count_space.
    iFrame "Htype Hcount H16".
    destruct n as [k|]; last by iFrame.
    change (24 ≤ length data)%nat in Hlen.
    have Hp16 := next_word_aligned _ Hp8. rewrite shift_loc_assoc in Hp16.
    iDestruct (split_word _ (drop 16 data) ltac:(rewrite length_drop; lia) Hp16 with "Hdata") as "[Hsize Hdata]".
    iEval (rewrite shift_loc_assoc drop_drop) in "Hdata".
    iFrame "Hdata Hsize". iApply (loc_in_bounds_shorten with "Hb"). exact Hlen.
  Qed.
End Storage.
