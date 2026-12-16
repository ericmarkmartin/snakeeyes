From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import IntegerCell BufferStorage MemoryGC GCReference GCHeader
  InitVar UnicodeExtent UnicodePartition BytesNewFrame.

Local Open Scope Z_scope.

(* The allocation formula uses offsetof(ob_sval)+1, not sizeof.
   Seven bytes of data suffice for the full 40-byte record bound
   required by Caesium's member access rule. *)
Definition bytes_extent (n : nat) := (33 + n)%nat.
Definition bytes_end (p : loc) (n : nat) := p +ₗ 32 +ₗ Z.of_nat n.
Definition bytes_limit := max_int i64 - 33.

Lemma bytes_extent_Z n : Z.of_nat (bytes_extent n) = 33 + Z.of_nat n.
Proof. rewrite /bytes_extent Nat2Z.inj_add. done. Qed.

Section Row.
  Context `{!refinedcG Σ}.

  Definition bytes_cells p n :=
    (p ↦|it_layout i64| ∗ (p +ₗ 8) ↦|void*| ∗ (p +ₗ 16) ↦|it_layout i64| ∗
      (p +ₗ 24) ↦|it_layout i64| ∗ byte_block (p +ₗ 32) n ∗ bytes_end p n ↦|it_layout u8|)%I.

  Lemma split_bytes_cells p n :
    has_layout_loc p void* -> byte_block p (bytes_extent n) ⊣⊢ bytes_cells p n.
  Proof.
    intros Hp. rewrite (split_block p (bytes_extent n) 32 ltac:(unfold bytes_extent; lia)).
    replace (bytes_extent n - 32)%nat with (S n) by (unfold bytes_extent; lia).
    rewrite (split_block p 32 8 ltac:(lia)) (split_block _ 24 8 ltac:(lia))
      (split_block _ 16 8 ltac:(lia)) !shift_loc_assoc (split_block (p +ₗ 32) (S n) n ltac:(lia)).
    replace (S n - n)%nat with 1%nat by lia.
    have H8 := unicode_word_offset p 8 Hp (ex_intro _ 1 eq_refl).
    have H16 := unicode_word_offset p 16 Hp (ex_intro _ 2 eq_refl).
    have H24 := unicode_word_offset p 24 Hp (ex_intro _ 3 eq_refl).
    rewrite /bytes_cells /bytes_end !block_layout.
    have Hz := has_layout_loc_1 (p +ₗ 32 +ₗ Z.of_nat n) (it_layout u8) eq_refl.
    iSplit.
    - iIntros "((H0 & H8 & H16 & H24) & Hbytes & Hend)". by iFrame.
    - iIntros "((_ & H0) & (_ & H8) & (_ & H16) & (_ & H24) & Hbytes & (_ & Hend))".
      by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bytes_raw p n :=
    (∃ data, ⌜length data = bytes_extent n⌝ ∗ owned_block (aligned_ticket token) ObjectDomain p data)%I.

  Definition bytes_ticket p n :=
    (⌜has_layout_loc p void*⌝ ∗ loc_in_bounds p 40 ∗ token ObjectDomain p (bytes_extent n))%I.

  Definition bytes_blank p n :=
    (bytes_ticket p n ∗ blank_header p (Some (Z.of_nat n)) ∗
      (p +ₗ 24) ↦|it_layout i64| ∗ byte_block (p +ₗ 32) n ∗ bytes_end p n ↦|it_layout u8|)%I.

  Lemma split_raw_bytes p n :
    loc_in_bounds p 40 ∗ bytes_raw p n ⊣⊢ bytes_blank p n.
  Proof.
    iSplit.
    - iIntros "(#Hbound & %raw & %Hlen & [%Ha Htoken] & Hraw)".
      iEval (rewrite Hlen) in "Htoken".
      iAssert (byte_block p (bytes_extent n)) with "[Hraw]" as "Hcells".
      { iExists raw. by iFrame. }
      iEval (rewrite (split_bytes_cells _ _ Ha)) in "Hcells".
      iDestruct "Hcells" as "(H0 & H8 & H16 & H24 & Hdata & Hz)".
      rewrite /bytes_blank /bytes_ticket /blank_header /type_space /count_space /size_space.
      iFrame. iFrame "% Hbound".
      repeat iSplit; iApply (loc_in_bounds_shorten with "Hbound").
      all: try change (ly_size GCNewCode.struct__object) with 16%nat.
      all: try change (ly_size InitCode.struct_varobject) with 24%nat.
      all: lia.
    - iIntros "((%Ha & #Hb & Htoken) & ([_ H8] & [_ H0] & [_ H16]) & H24 & Hdata & Hz)".
      iAssert (byte_block p (bytes_extent n)) with "[H0 H8 H16 H24 Hdata Hz]" as "Hraw".
      { rewrite (split_bytes_cells _ _ Ha). by iFrame. }
      iDestruct "Hraw" as (raw Hlen) "Hraw". iFrame "Hb". iExists raw. iFrame "Hraw".
      rewrite Hlen. by iFrame.
  Qed.

  Definition bytes_record e p n :=
    (bytes_ticket p n ∗ written_header p (bn_type e) (Some (Z.of_nat n)) ∗
      integer_field (p +ₗ 24) i64 (-1) ∗ bytes_end p n ↦ [zero_byte])%I.

  Definition bytes_private e p n := (bytes_record e p n ∗ byte_block (p +ₗ 32) n)%I.
End Row.
