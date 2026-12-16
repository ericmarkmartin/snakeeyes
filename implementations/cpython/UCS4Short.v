From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch WideText.
From SnakeEyes.CPython Require Import UCS4Frame UCS4Entry UCS4Header UCS4Room UCS4Tail
  UnicodeSized ReserveCells IntegerCell.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ucs_report e := text_set (uc_short e) (uc_system e) (uc_message e).

Definition ucs_clear (a b : loc) :=
  ((use{IntOp i32} (Val a)) &&{IntOp i32, IntOp i32, i32}
    ((UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32))
      <{IntOp i64, IntOp i64, i32} (use{IntOp i64} (Val b))))%E.

Section Short.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_ucs_clear a b flag cap Φ :
    integer_field a i32 flag -∗ integer_field b i64 cap -∗
    (integer_field a i32 flag -∗ integer_field b i64 cap -∗
      Φ (i2v (bool_to_Z (bool_decide (flag ≠ 0) && (0 <? cap))) i32)) -∗
    WP ucs_clear a b {{ Φ }}.
  Proof.
    iIntros "Ha Hb Hnext". rewrite /ucs_clear /LogicalAnd. wp_bind.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iApply (wp_if_int _ _ _ _ _ _ Hv). destruct (bool_decide (flag ≠ 0)); last first.
    { iApply @wp_value. by iApply ("Hnext" with "Ha Hb"). }
    wp_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|].
    iNext. wp_bind. iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb".
    wp_bind. iApply (wp_int_lt _ _ _ 0 cap); [done|done|]. iNext.
    iApply (wp_if_int _ _ _ _ _ (bool_to_Z (bool_decide (0 < cap)))); first by rewrite i2v_bool_Some.
    have -> : (0 <? cap) = bool_decide (0 < cap)
      by destruct (Z.ltb_spec 0 cap); case_bool_decide; try done; lia.
    destruct (bool_decide (0 < cap)); iApply @wp_value; by iApply ("Hnext" with "Ha Hb").
  Qed.

  Lemma wps_ucs_null e f p d width n flag Φ :
    ucs_idle f -∗ ucs_data f p d width n flag -∗ worker_space f -∗
    Φ (val_of_loc NULL_loc) -∗ WPs Goto "#36" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hidle Hdata Hworker Hnext".
    iDestruct (forget_ucs_data with "Hidle Hdata") as "[Hargs Hheader]".
    ucs_jump. iApply wps_return. by iFrame.
  Qed.

  (* The fixed-arity formatting call is performed before the optional
     store, so its service may observe the original buffer. *)
  Lemma wps_ucs_short e f p cap d width n flag old Φ :
    ucs_counts f cap (ucs_need n flag) -∗ ucs_data f p d width n flag -∗
    worker_space f -∗ target UCS4 p cap (Some old) [] -∗
    WP ucs_report e {{ _, target UCS4 p cap (Some old)
      (short_write (bool_decide (flag ≠ 0)) cap) -∗ Φ (val_of_loc NULL_loc) }} -∗
    WPs Goto "#35" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "(Ha & Hcap & Hneed) (Hp & Hd & Hk & Hn & Hflag) Hworker Htarget Hcall".
    ucs_jump. rewrite /AddrOf. wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_ucs_clear with "Hflag Hcap"). iIntros "Hflag Hcap".
    iDestruct (forget_ucs_counts f cap (ucs_need n flag) with "[$Ha $Hcap $Hneed]") as "Hidle".
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (flag ≠ 0) && (0 <? cap))));
      first by rewrite i2v_bool_Some.
    rewrite /short_write. destruct (bool_decide (flag ≠ 0) && (0 <? cap))%bool eqn:Hwrite.
    - apply andb_true_iff in Hwrite as [_ Hcap]. apply Z.ltb_lt in Hcap.
      iDestruct (ucs_target p cap old [0] ltac:(change (1 ≤ cap); lia) with "Htarget") as "[Hz Hclose]".
      iDestruct (ucs_word with "Hz") as "Hz".
      ucs_jump. wps_bind. iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      iApply (wps_ucs_zero _ _ _ _ 0 emp with "[] Hp [Hz]").
      + iIntros (Ψ) "Hnext". iApply @wp_value. by iApply ("Hnext" with "[] []").
      + by rewrite offset_loc_0.
      + iIntros "_ Hp Hz". rewrite offset_loc_0.
        iApply (wps_ucs_null _ _ p d width n flag with "Hidle [$Hp $Hd $Hk $Hn $Hflag] Hworker").
        iApply "Hout". iApply "Hclose". done.
    - ucs_jump. iApply (wps_ucs_null _ _ p d width n flag
        with "Hidle [$Hp $Hd $Hk $Hn $Hflag] Hworker"). by iApply "Hout".
  Qed.

  Lemma wps_ucs_capacity e f p cap d width n flag old Φ :
    ucs_counts f cap (ucs_need n flag) -∗ ucs_data f p d width n flag -∗
    worker_space f -∗ target UCS4 p cap (Some old) [] -∗
    (if cap <? ucs_need n flag then
       WP ucs_report e {{ _, target UCS4 p cap (Some old)
         (short_write (bool_decide (flag ≠ 0)) cap) -∗ Φ (val_of_loc NULL_loc) }}
     else ucs_idle f -∗ ucs_data f p d width n flag -∗
       worker_space f -∗ target UCS4 p cap (Some old) [] -∗
       WPs Goto "#2" {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto "#34" {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "(Ha & Hcap & Hneed) Hdata Hworker Htarget Hnext".
    ucs_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hcap"). iIntros (v Hv) "Hcap".
    iApply wp_right_operand. iApply (wp_read_integer with "Hneed"). iIntros (u Hu) "Hneed".
    iApply (wp_int_lt _ _ _ cap (ucs_need n flag)); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (cap < ucs_need n flag))));
      first by rewrite i2v_bool_Some.
    destruct (Z.ltb_spec cap (ucs_need n flag)) as [Hlt|Hge].
    - rewrite (bool_decide_true (cap < ucs_need n flag)); last done.
      by iApply (wps_ucs_short with "[$Ha $Hcap $Hneed] Hdata Hworker Htarget Hnext").
    - rewrite (bool_decide_false (cap < ucs_need n flag)); last lia. ucs_jump.
      iApply ("Hnext" with "[Ha Hcap Hneed] Hdata Hworker Htarget").
      by iApply (forget_ucs_counts f cap (ucs_need n flag) with "[$Ha $Hcap $Hneed]").
  Qed.
End Short.
