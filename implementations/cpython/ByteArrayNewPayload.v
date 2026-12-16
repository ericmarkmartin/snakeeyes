From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  ShortCircuit GCMalloc ReferenceWrappers BufferStorage BytesNewCopy
  ByteArrayNewFrame ByteArrayNewStorage ByteArrayNewFinish ByteArrayNewEnd ByteArrayNewCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition array_copy_test (a b : loc) :=
  ((BinOp (NeOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (Val NULL_loc))
    &&{IntOp i32, IntOp i32, i32} (BinOp (GtOp i32) (IntOp i64) (IntOp i64)
      (use{IntOp i64} (Val b)) (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32))))%E.

Section Payload.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Lemma wp_array_copy_test a b src n Φ :
    0 < n -> pointer_word a src -∗ integer_field b i64 n -∗ wp_if_precond src -∗
    (pointer_word a src -∗ integer_field b i64 n -∗
      Φ (i2v (bool_to_Z (bool_decide (src ≠ NULL_loc))) i32)) -∗
    WP array_copy_test a b {{ Φ }}.
  Proof.
    iIntros (Hpos) "Ha Hb Hsrc Hnext". rewrite /array_copy_test.
    iApply wp_and_left. iApply wp_left_operand.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_reference_test _ _ _ (val_to_of_loc src) with "Hsrc").
    case_bool_decide.
    - iApply wp_and_true. iApply wp_left_operand.
      iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_gt _ _ _ n 0); [done|done|]. iNext. rewrite bool_decide_true; last lia.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply ("Hnext" with "Ha Hb").
    - iApply wp_and_false. by iApply ("Hnext" with "Ha Hb").
  Qed.

  Lemma wps_array_payload e a b c d p base src q n alloc data Φ :
    (0 < n)%nat -> array_set_size e -∗ array_copy_entry e data -∗ loc_in_bounds p 56 -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    integer_field c i64 alloc -∗ pointer_word d p -∗
    array_remaining p -∗ pointer_word (p +ₗ 32) base -∗
    bytes_argument src q n data -∗ byte_block base n -∗ (base +ₗ n) ↦|it_layout u8| -∗
    (bytes_argument src q n data -∗ array_record p (Z.of_nat n) alloc base -∗
      array_payload base n data -∗ (base +ₗ n) ↦ [zero_byte] -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#7" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}.
  Proof.
    iIntros (Hpos) "#Hset Hcopy #Hp Ha Hb Hc Hd Hrow Hdata Hsrc Hdst Hzero Hnext".
    iAssert (bytes_argument src q n data ∗ wp_if_precond src)%I
      with "[Hsrc]" as "[Hsrc Htest]".
    { destruct data as [bs|].
      - iDestruct "Hsrc" as "[%Hlen Hsrc]".
        iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hsrcb".
        iSplitL "Hsrc"; first by iFrame. by iApply wp_if_precond_alloc.
      - iDestruct "Hsrc" as %->. iSplit; first done. iApply wp_if_precond_null. }
    array_new_jump. wps_bind.
    iApply (wp_array_copy_test with "Ha Hb Htest"); first lia. iIntros "Ha Hb".
    destruct data as [bs|].
    - iDestruct "Hsrc" as "[%Hlen Hsrc]".
      iAssert (⌜src ≠ NULL_loc⌝)%I as %Hnz.
      { by iDestruct (bytes_source_allocated with "Hsrc") as "[% _]". }
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_array_copy _ _ _ _ _ _ _ _ _ _ _ _ Hlen
        with "Hcopy Hp Ha Hb Hd Hdata Hsrc Hdst").
      iIntros "Ha Hb Hd Hdata Hsrc Hdst".
      iApply (wps_array_end with "Hset Hp Ha Hb Hc Hd Hrow Hdata Hzero").
      iIntros "Hrow Hzero". by iApply ("Hnext" with "[$Hsrc] Hrow Hdst Hzero").
    - iDestruct "Hsrc" as %->. rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. array_new_jump.
      iApply (wps_array_end with "Hset Hp Ha Hb Hc Hd Hrow Hdata Hzero").
      iIntros "Hrow Hzero". by iApply ("Hnext" with "[] Hrow Hdst Hzero").
  Qed.
End Payload.
