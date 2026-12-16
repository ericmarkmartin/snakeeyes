From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import BufferStorage UnicodeUnit UnicodeRecord UnicodeClass UnicodeExtent.

Local Open Scope Z_scope.

Section Partition.
  Context `{!refinedcG Σ}.

  Definition common_header_space p :=
    (p ↦|it_layout i64| ∗ (p +ₗ 8) ↦|void*| ∗ blank_flags p ∗
      byte_block (p +ₗ 33) 7)%I.

  Lemma aligned_block p ly :
    has_layout_loc p ly -> byte_block p (ly_size ly) ⊣⊢ p ↦|ly|.
  Proof. intros Hp. rewrite block_layout. iSplit; [by iIntros "$"|by iIntros "[_ $]"]. Qed.

  (* Only one byte of the state word is projected. Keep all padding
     so a later proof can recover the full raw allocation. *)
  Lemma split_common_header p :
    has_layout_loc p void* -> byte_block p 40 ⊣⊢ common_header_space p.
  Proof.
    intros Hp. rewrite (split_block p 40 8 ltac:(lia))
      (split_block _ 32 8 ltac:(lia)) (split_block _ 24 8 ltac:(lia))
      (split_block _ 16 8 ltac:(lia)) !shift_loc_assoc.
    rewrite (split_block (p +ₗ 32) 8 1 ltac:(lia)) shift_loc_assoc.
    have H8 := unicode_word_offset p 8 Hp (ex_intro _ 1 eq_refl).
    have H16 := unicode_word_offset p 16 Hp (ex_intro _ 2 eq_refl).
    have H24 := unicode_word_offset p 24 Hp (ex_intro _ 3 eq_refl).
    rewrite /common_header_space /blank_flags.
    iSplit.
    - iIntros "(H0 & H8 & H16 & H24 & H32 & $)".
      iSplitL "H0".
      + by iApply (aligned_block p (it_layout i64) Hp).
      + iSplitL "H8"; first by iApply (aligned_block _ void* H8).
        iSplitL "H16"; first by iApply (aligned_block _ (it_layout i64) H16).
        iSplitL "H24"; first by iApply (aligned_block _ (it_layout i64) H24).
        by iApply (aligned_block _ (it_layout u8) (has_layout_loc_1 _ (it_layout u8) eq_refl)).
    - rewrite !block_layout. iIntros "((_ & H0) & (_ & H8) & ((_ & H16) & (_ & H24) & (_ & H32)) & H33)".
      by iFrame.
  Qed.

  Lemma split_compact_header p :
    has_layout_loc p void* -> byte_block p 56 ⊣⊢ common_header_space p ∗ blank_cache p.
  Proof.
    intros Hp. rewrite (split_block p 56 40 ltac:(lia)) (split_common_header _ Hp)
      (split_block _ 16 8 ltac:(lia)) shift_loc_assoc.
    have H40 := unicode_word_offset p 40 Hp (ex_intro _ 5 eq_refl).
    have H48 := unicode_word_offset p 48 Hp (ex_intro _ 6 eq_refl).
    rewrite /blank_cache !block_layout. iSplit.
    - iIntros "($ & H40 & H48)". by iFrame.
    - iIntros "($ & (_ & H40) & (_ & H48))". by iFrame.
  Qed.

  Lemma split_new_header p c :
    has_layout_loc p void* ->
    byte_block p (new_extent c) ⊣⊢
      common_header_space p ∗ if class_ascii c then emp else blank_cache p.
  Proof.
    intros Hp. have -> : new_extent c = (if class_ascii c then 40 else 56)%nat by destruct c.
    destruct (class_ascii c); last by apply split_compact_header.
    by rewrite bi.sep_emp (split_common_header _ Hp).
  Qed.
End Partition.
