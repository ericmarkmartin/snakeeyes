From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack StatefulDecode Branch.
From SnakeEyes.CPython Require Import UTF8Frame UTF8Count UnicodeDecode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Start.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma uf_close f p iv n out Φ v :
    uf_layout f -> val_to_Z iv i64 = Some n ->
    uf_inputs f p iv out -∗ uf_locals f -∗ Φ v -∗ uf_post f Φ v.
  Proof.
    iIntros ([Hs [Hn Hout]] Hi) "(Hs & Hn & Hout) Hlocals HΦ".
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    iPoseProof (forget_int _ _ _ _ Hn Hi with "Hn") as "Hn".
    iPoseProof (forget_pointer _ _ Hout with "Hout") as "Hout". by iFrame.
  Qed.

  Lemma wps_utf8_start e f p iv n out Φ :
    uf_layout f -> val_to_Z iv i64 = Some n ->
    uf_inputs f p iv out -∗
    (uf_inputs f p iv out -∗ WPs Goto (if decide (n = 0) then "#69" else "#1")
      {{ utf8_blocks e f, uf_post f Φ }}) -∗
    WPs Goto "#0" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros ([_ [Hn _]] Hi) "(Hs & Hn & Hout) Hnext".
    utf8_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hi with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "[$Hs $Hn $Hout]").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      utf8_jump. by iApply ("Hnext" with "[$Hs $Hn $Hout]").
  Qed.

  (* Zero bytes do not require even the first character to be readable.
     If requested, the consumed count is stored before the singleton call. *)
  Lemma wps_utf8_empty e f p iv out saved Φ :
    uf_layout f -> val_to_Z iv i64 = Some 0 ->
    uf_inputs f p iv out -∗ uf_locals f -∗ count_slot out saved -∗
    (count_post out saved (full_count saved 0) -∗
      WP Call (Val (uw_empty e)) [] {{ Φ }}) -∗
    WPs Goto "#69" {{ utf8_blocks e f, uf_post f Φ }}.
  Proof.
    iIntros (Hl Hi) "(Hs & Hn & Hout) Hlocals Hslot Hnext".
    have Hout := proj2 (proj2 Hl).
    iAssert (uf_consumed f ↦ val_of_loc out -∗ count_post out saved (full_count saved 0) -∗
      WPs Goto "#70" {{ utf8_blocks e f, uf_post f Φ }})%I
      with "[Hs Hn Hlocals Hnext]" as "Hdone".
    { iIntros "Hout Hslot". utf8_jump. utf8_jump. wps_bind.
      iApply (wp_wand with "(Hnext Hslot)"). iIntros (v) "HΦ". iApply wps_return.
      by iApply (uf_close _ _ _ _ _ _ _ Hl Hi with "[$Hs $Hn $Hout] Hlocals HΦ"). }
    utf8_jump. iApply (wps_count_guard _ _ _ _ _ _ _ _ Hout with "Hout Hslot").
    iIntros "Hout Hslot". destruct saved as [old|].
    - utf8_jump. wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      wps_bind. iApply (wp_ptr_local _ _ _ Hout with "Hout"). iIntros "Hout".
      iApply (wps_count_write _ _ _ _ _ 0 with "Hslot"); first done. by iApply "Hdone".
    - utf8_jump. by iApply ("Hdone" with "Hout Hslot").
  Qed.

  Theorem wp_utf8_empty e api p iv errors out saved Φ :
    val_to_Z iv i64 = Some 0 ->
    fntbl_entry api (utf8_body e) -∗ count_slot out saved -∗
    (count_post out saved (full_count saved 0) -∗
      WP Call (Val (uw_empty e)) [] {{ Φ }}) -∗
    WP utf8_core api p iv errors out {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hslot Hnext".
    iApply (wp_utf8_frame _ _ _ _ _ _ _ _ Hi with "Hfn"). iIntros (f Hl) "Ha Hlocals".
    iApply (wps_utf8_start _ _ _ _ _ _ _ Hl Hi with "Ha"). iIntros "Ha".
    by iApply (wps_utf8_empty _ _ _ _ _ _ _ Hl Hi with "Ha Hlocals Hslot Hnext").
  Qed.
End Start.
