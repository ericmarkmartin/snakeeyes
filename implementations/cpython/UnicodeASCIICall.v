From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import StringBuffers Branch.
From SnakeEyes.CPython Require Import Fields ASCIIMask ReserveCells IntegerCell UCS4Widen
  MemCompare UnicodeUnit UnicodeClass UnicodeOrder UnicodeJoinSource UnicodeJoinText
  UnicodeASCIIFrame UnicodeASCIIPrefix UnicodeASCIIDecide.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uca_call e (b : loc) (f : var_name -> loc) :=
  (Call (Val (uca_memcmp e)) [use{PtrOp} (Val (f "data_byte")); use{PtrOp} (Val b);
    use{IntOp u64} (Val (f "len"))])%E.

Section Call.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition uca_lengths f n m :=
    (integer_field (f "len1") u64 n ∗ integer_field (f "len2") u64 m)%I.

  Lemma wps_uca_lib e a b f p x s q β bs Φ :
    class_width (ui_class x) = ByteWidth -> uj_text x s ->
    mem_compare (uca_memcmp e) -∗ pointer_word b q -∗
    pointer_word (f "data_byte") (ui_payload p x) -∗
    uca_lengths f (character_count s) (Z.of_nat (length bs)) -∗
    integer_field (f "len") u64 (Z.min (character_count s) (Z.of_nat (length bs))) -∗
    f "cmp" ↦|it_layout i32| -∗ uj_source p x -∗ q ↦{β} terminated bs -∗
    (pointer_word b q -∗ uca_byte_slots f -∗ uj_source p x -∗ q ↦{β} terminated bs -∗
      Φ (i2v (compare_text s (byte_val <$> bs)) i32)) -∗
    WPs (Val (f "cmp") <-{IntOp i32} uca_call e b f; uca_if_cmp f) {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hwidth Hx) "Hapi Hb Hd [Hn Hm] Hlen Hcmp Hs Hstr Hnext".
    wps_bind. rewrite /uca_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hd"). iIntros "Hd".
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_read_integer with "Hlen"). iIntros (nv Hv) "Hlen".
    iPoseProof (wp_uca_prefix _ _ _ _ _ _ _ _ Hwidth Hx Hv
      with "Hapi Hs Hstr") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (zv) "(Hs & Hstr & %z & %Hz)".
    destruct Hz as [Hz Hsgn]. iApply (wps_set_integer _ _ _ _ _ _ _ Hz with "Hcmp").
    iIntros "Hcmp". iApply (wps_uca_decide with "Hn Hm Hcmp"). iIntros "Hn Hm Hcmp".
    rewrite /uca_prefix in Hsgn. iEval (rewrite (uo_total s (byte_val <$> bs)) -Hsgn
      /character_count length_fmap) in "Hnext".
    iApply ("Hnext" with "Hb [Hd Hn Hm Hlen Hcmp] Hs Hstr").
    iFrame "Hn Hm Hcmp". iSplitL "Hd"; [by iApply forget_word|by iApply forget_integer].
  Qed.
End Call.
