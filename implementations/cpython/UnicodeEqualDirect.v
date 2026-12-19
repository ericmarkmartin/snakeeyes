From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell TruthOps UCS4Widen
  ShortCircuit ASCIIMask MemCompare UnicodeJoinProbe UnicodeEqualMemory.

Local Open Scope Z_scope.

Definition ue_direct (cmp b c len : loc) (measure get : expr) :=
  ((Val len) <-{IntOp i64} measure;
    Return (LogicalAnd (IntOp i32) (IntOp i32) i32
      (BinOp (EqOp i32) (IntOp i64) (IntOp i64)
        (use{IntOp i64} (Val c)) (use{IntOp i64} (Val len)))
      (BinOp (EqOp i32) (IntOp i32) (IntOp i32)
        (Call (Val cmp) [get; use{PtrOp} (Val b);
          UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val len))]) (i2v 0 i32))))%E.

Section Direct.
  Context `{!refinedcG Σ}.

  (* Both early returns in PyUnicode_EqualToUTF8AndSize share this
     shape. With different lengths, even the data accessor is skipped. *)
  Lemma wps_ue_direct (cmp : loc) b c len measure get P k s q β bs Q Φ :
    uj_value P measure i64 (character_count s) -∗ reads_ptr P get k -∗
    ue_buffer k s P -∗ mem_compare cmp -∗ P -∗ pointer_word b q -∗
    integer_field c i64 (character_count (byte_val <$> bs)) -∗
    len ↦|it_layout i64| -∗ q ↦{β} scan_bytes bs -∗
    (P -∗ pointer_word b q -∗ integer_field c i64 (character_count (byte_val <$> bs)) -∗
      len ↦|it_layout i64| -∗ q ↦{β} scan_bytes bs -∗
      Φ (i2v (same_text s (byte_val <$> bs)) i32)) -∗
    WPs ue_direct cmp b c len measure get {{ Q, Φ }}.
  Proof.
    iIntros "#Hsize #Hget #Hloan #Hcmp HP Hb Hc Hlen Hstr Hnext".
    rewrite /ue_direct. wps_bind. iApply ("Hsize" with "HP"). iIntros (v Hv) "HP".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hlen"). iIntros "Hlen".
    wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_read_integer with "Hc"). iIntros (sv Hsv) "Hc".
    iApply wp_right_operand. iApply (wp_read_integer with "Hlen"). iIntros (lv Hlv) "Hlen".
    iApply (wp_int_eq _ _ _ _ _ _ Hsv Hlv). iNext.
    case_bool_decide as Hsame; last first.
    { iApply wp_and_false. iApply wps_return.
      iPoseProof (forget_integer with "Hlen") as "Hlen".
      rewrite (ue_byte_count _ _ Hsame). by iApply ("Hnext" with "HP Hb Hc Hlen Hstr"). }
    iApply wp_and_true. iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hget" with "HP"). iIntros "HP".
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply wp_operand. iApply (wp_read_integer with "Hlen"). iIntros (n Hn) "Hlen".
    iApply (wp_integer_cast _ _ _ _ _ Hn).
    { have Hmax := val_to_Z_in_range _ _ _ Hn.
      change (-2^63 ≤ character_count s ≤ 2^63-1) in Hmax.
      change (0 ≤ character_count s ≤ 2^64-1). rewrite /character_count in Hmax *. lia. }
    iIntros (i Hi). iPoseProof (wp_ue_memcmp _ _ _ _ _ _ _ _ Hsame Hi
      with "Hcmp Hloan HP Hstr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(HP & Hstr & %z & %Hz)".
    destruct Hz as [Hr Hz]. iApply (wp_int_eq _ _ _ _ 0 _ Hr); first done. iNext.
    iPoseProof (forget_integer with "Hlen") as "Hlen".
    rewrite -Hz. destruct (bool_decide (z = 0)).
    - iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. iApply wps_return.
      by iApply ("Hnext" with "HP Hb Hc Hlen Hstr").
    - iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. iApply wps_return.
      by iApply ("Hnext" with "HP Hb Hc Hlen Hstr").
  Qed.
End Direct.
