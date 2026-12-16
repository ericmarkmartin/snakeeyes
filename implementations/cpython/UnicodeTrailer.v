From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import UnicodeNewCode UnicodeUnit UnicodeRecord UnicodeStore
  IntegerCell StoreMember Fields TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Trailer.
  Context `{!refinedcG Σ}.

  Lemma wps_canonical_terminator width d j base n s Q Φ :
    has_layout_loc d void* ->
    d ↦ val_of_loc base -∗ integer_field j i64 n -∗
    unit_address base width n ↦|it_layout (unit_type width)| -∗
    (d ↦ val_of_loc base -∗ integer_field j i64 n -∗
      canonical_zero (unit_address base width n) width -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val d)))
          at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
            (use{IntOp i64} (Val j)) <-{IntOp (unit_type width)}
          UnOp (CastOp (IntOp (unit_type width))) (IntOp i32) (i2v 0 i32);
         s) {{ Q, Φ }}.
  Proof.
    iIntros (Hd) "Hd (%Hj & %iv & %Hi & Hj) Hlast Hnext".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 (unit_type width)) 0);
      [done|by destruct width|]. iNext.
    have Hzero : val_to_Z (i2v 0 (unit_type width)) (unit_type width) = Some 0 by destruct width.
    iApply (wps_store_unit_value width _ _ _ _ _ _ _ _ _ _ Hd Hj Hi Hzero with "Hd Hj Hlast").
    iIntros "Hd Hj %Hloc Hlast". iApply ("Hnext" with "Hd [Hj] [$Hlast]"); last done.
    iSplit; first done. iExists iv. by iFrame.
  Qed.

  Lemma wps_terminator width d j base n s Q Φ :
    has_layout_loc d void* ->
    d ↦ val_of_loc base -∗ integer_field j i64 n -∗
    unit_address base width n ↦|it_layout (unit_type width)| -∗
    (d ↦ val_of_loc base -∗ integer_field j i64 n -∗
      integer_field (unit_address base width n) (unit_type width) 0 -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val d)))
          at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
            (use{IntOp i64} (Val j)) <-{IntOp (unit_type width)}
          UnOp (CastOp (IntOp (unit_type width))) (IntOp i32) (i2v 0 i32);
         s) {{ Q, Φ }}.
  Proof.
    iIntros (Hd) "Hd Hj Hlast Hnext".
    iApply (wps_canonical_terminator width _ _ _ _ _ _ _ Hd with "Hd Hj Hlast").
    iIntros "Hd Hj Hlast". iApply ("Hnext" with "Hd Hj"). by iApply canonical_zero_field.
  Qed.

  Lemma wps_clear_utf8 a p s Q Φ :
    has_layout_loc a void* -> loc_in_bounds p 56 -∗
    a ↦ val_of_loc p -∗ blank_cache p -∗
    (a ↦ val_of_loc p -∗ clear_cache p -∗ WPs s {{ Q, Φ }}) -∗
    WPs ((!{PtrOp} (Val a)) at{struct_new_compact} "utf8" <-{PtrOp} NULL;
         (!{PtrOp} (Val a)) at{struct_new_compact} "utf8_length" <-{IntOp i64}
            UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32);
         s) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "#Hp Ha [Hlen Hptr] Hnext".
    iPoseProof (read_local a p Ha) as "#Hread".
    iApply (wps_store_member struct_new_compact "utf8" (p +ₗ 48) PtrOp with "Hread Hp Ha Hptr");
      [by eexists|done|apply val_of_loc_n_length|].
    iIntros (Hptr) "Ha Hptr". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_integer_member struct_new_compact "utf8_length" (p +ₗ 40) i64 0
      with "Hread Hp Ha Hlen"); [by eexists|done|done|].
    iIntros "Ha Hlen". iApply ("Hnext" with "Ha"). by iFrame.
  Qed.
End Trailer.
