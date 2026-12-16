From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Indexed Memory BufferLayout.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell BufferStorage
  BytesNewCopy ByteArrayNewFrame ByteArrayNewStorage ByteArrayNewFinish
  ByteArrayNewCopy ByteArrayNewPayload ByteArrayNewAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition array_capacity n := if decide (n = 0%nat) then 0%nat else S n.

Section Row.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Definition array_buffer base n data :=
    (if decide (n = 0%nat) then ⌜base = NULL_loc⌝ else
      ⌜base ≠ NULL_loc⌝ ∗ token MemDomain base (S n) ∗
      array_payload base n data ∗ (base +ₗ n) ↦ [zero_byte])%I.

  Definition array_row p n data :=
    (∃ base, array_record p (Z.of_nat n) (Z.of_nat (array_capacity n)) base ∗
      array_buffer base n data)%I.

  (* Preserve the allocator's choice of initial contents up to the
     failure continuation. Only the successful path may forget the
     representation of all four remaining words. *)
  Definition array_paths e p n data Φ :=
    (loc_in_bounds p 56 ∗ (p +ₗ 32) ↦|void*| ∗
      ((if decide (n = 0%nat) then emp else array_abort e p Φ) ∧
       (array_remaining p ∗ (array_row p n data -∗ Φ (val_of_loc p)))))%I.

  Definition array_out src q n data Φ v := (bytes_argument src q n data ∗ Φ v)%I.

  Lemma wps_array_row e a b c d src q n p data Φ :
    Z.of_nat n < max_int i64 ->
    array_set_size e -∗ array_copy_entry e data -∗ malloc_api token MemDomain (an_malloc e) -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    c ↦|it_layout i64| -∗ pointer_word d p -∗ bytes_argument src q n data -∗
    array_paths e p n data Φ -∗
    WPs Goto "#3" {{ array_new_blocks e a b c d,
      array_new_post a b c d (array_out src q n data Φ) }}.
  Proof.
    iIntros (Hlimit) "#Hset Hcopy #Hmalloc Ha Hb Hc Hd Harg (#Hp & Hdata & Hpaths)".
    array_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ _ 0 _ Hv); first done. iNext.
    case_bool_decide as Hzero.
    - have -> : n = 0%nat by lia. iDestruct "Hpaths" as "[_ [Hrest Hnext]]".
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_empty_array with "Hset Ha Hb Hc Hd [$Hp $Hrest $Hdata]").
      iIntros "Hrow". iFrame "Harg". iApply "Hnext". iExists NULL_loc. by iFrame.
    - have Hpos : (0 < n)%nat by lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_array_allocate _ _ _ _ _ _ _ _ _ _ Hlimit with "Hmalloc Hp Ha Hb Hc Hd Hdata").
      iSplit.
      + iDestruct "Hpaths" as "[Habort _]".
        iEval (rewrite decide_False; last lia) in "Habort".
        iIntros "Hdata". iApply (wp_wand with "(Habort Hdata)"). iIntros (u) "Hoom".
        iApply (wp_wand with "Hoom"). iIntros (r) "Hpost". by iFrame.
      + iDestruct "Hpaths" as "[_ [Hrest Hnext]]".
        iIntros (base) "(%Hnz & Hticket & Hblock) Ha Hb Hc Hd Hdata".
        have Htail : (S n - n)%nat = 1%nat by lia.
        iAssert (byte_block base n ∗ byte_block (base +ₗ n) 1)%I
          with "[Hblock]" as "[Hdst Hzero]".
        { rewrite -Htail -(split_block base (S n) n ltac:(lia)). done. }
        iApply (wps_array_payload _ _ _ _ _ _ _ _ _ _ _ _ _ Hpos
          with "Hset Hcopy Hp Ha Hb Hc Hd Hrest Hdata Harg Hdst [Hzero]").
        { rewrite block_layout. iFrame. by iPureIntro; apply has_layout_loc_1. }
        iIntros "Harg Hrow Hdst Hzero". iFrame "Harg". iApply "Hnext". iExists base.
        rewrite /array_capacity /array_buffer !decide_False; try lia. by iFrame.
  Qed.
End Row.
