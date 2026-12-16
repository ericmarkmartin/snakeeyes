From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import BufferStorage ReserveCells IntegerCell GCHeader
  InitVar Increment CountWord GCReference ObjectBlank UnicodeExtent UnicodePartition
  ObjectNewMemory ByteArrayExports.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.

  (* The data pointer is stored before all four of these words. *)
  Definition array_remaining p :=
    (size_space p ∗ (p +ₗ 24) ↦|it_layout i64| ∗
      (p +ₗ 40) ↦|void*| ∗ (p +ₗ 48) ↦|it_layout i64|)%I.

  Definition array_blank p :=
    (loc_in_bounds p 56 ∗ array_remaining p ∗ (p +ₗ 32) ↦|void*|)%I.

  Definition array_record p n alloc base :=
    (size_word p n ∗ integer_field (p +ₗ 24) i64 alloc ∗
      pointer_word (p +ₗ 32) base ∗ pointer_word (p +ₗ 40) base ∗
      array_exports p 0)%I.

  Lemma forget_array_record p n alloc base :
    array_record p n alloc base -∗ array_blank p.
  Proof.
    iIntros "(Hsize & Halloc & Hdata & Hstart & $ & Hexports)".
    iPoseProof (close_size_space with "Hsize") as "$".
    iPoseProof (forget_integer with "Halloc") as "$".
    iPoseProof (forget_word with "Hstart") as "$".
    iPoseProof (forget_integer with "Hexports") as "$".
    by iApply (forget_word with "Hdata").
  Qed.

  Lemma array_tail p :
    has_layout_loc p void* ->
    loc_in_bounds p 56 ∗ byte_block (p +ₗ 16) 40 ⊣⊢ array_blank p.
  Proof.
    intros Hp. rewrite (split_block _ 40 8 ltac:(lia))
      (split_block _ 32 8 ltac:(lia)) (split_block _ 24 8 ltac:(lia))
      (split_block _ 16 8 ltac:(lia)) !shift_loc_assoc.
    rewrite /array_blank /array_remaining /size_space !block_layout. iSplit.
    - iIntros "[#Hb (H16 & H24 & H32 & H40 & H48)]".
      iAssert (loc_in_bounds p 24) as "#Hs".
      { iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iFrame "Hb Hs H16 H24 H40 H48 H32".
      repeat iSplit; iPureIntro;
        by apply unicode_word_offset; [done|apply Z.mod_divide].
    - iIntros "(#Hb & ((_ & _ & H16) & (_ & H24) & (_ & H40) & (_ & H48)) & _ & H32)".
      by iFrame "Hb H16 H24 H40 H48 H32".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_object p t :=
    (⌜has_layout_loc p void*⌝ ∗ token ObjectDomain p 56 ∗
      type_word p t ∗ low_count p 1 ∗ upper_half p)%I.

  Lemma open_new_array p t :
    new_block_owner token p t None 56 -∗ array_object p t ∗ array_blank p.
  Proof.
    iIntros "[(Htype & Hlo & Hhi & _) (%Hp & Hb & Hticket & Htail)]".
    rewrite -(array_tail p Hp). by iFrame.
  Qed.
End Storage.
