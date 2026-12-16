From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCMalloc UnicodeUnit
  UCS4Input UCS4Room UCS4Widen UCS4Step FromWideWord FromWideLoad FromWideScanFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition mf_read f r :=
  (Val (mf_ch f) <-{IntOp u32} fw_load (mf_iter f) r;
    ucs_move (mf_iter f) LongWidth 1
      (if{IntOp i32, Some "#4"}:
         (use{IntOp u32} (Val (mf_ch f))) >{IntOp u32,IntOp u32,i32}
           (use{IntOp u32} (!{PtrOp} (Val (mf_peak f))))
       then Goto "#5" else Goto "#8"))%E.

Definition mf_update f :=
  ((!{PtrOp} (Val (mf_peak f))) <-{IntOp u32} use{IntOp u32} (Val (mf_ch f));
    if{IntOp i32, None}:
      (use{IntOp u32} (!{PtrOp} (Val (mf_peak f)))) >{IntOp u32,IntOp u32,i32}
        (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 1114111 i32))
    then Goto "#6" else Goto "#7")%E.

Lemma mf_read_lookup e r f : mf_blocks e r f !! "#2" = Some (mf_read f r).
Proof. by destruct r. Qed.
Lemma mf_update_lookup e r f : mf_blocks e r f !! "#5" = Some (mf_update f).
Proof. by destruct r. Qed.

Section ScanStep.
  Context `{!refinedcG Σ}.

  Lemma wp_read_pointed a p it k (Φ : val -> iProp Σ) :
    pointer_word a p -∗ integer_field p it k -∗
    (∀ v, ⌜val_to_Z v it = Some k⌝ -∗ pointer_word a p -∗ integer_field p it k -∗ Φ v) -∗
    WP (use{IntOp it} (!{PtrOp} (Val a)))%E {{ Φ }}.
  Proof.
    iIntros "Ha Hp Hnext". wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_read_integer with "Hp"). iIntros (v Hv) "Hp".
    by iApply ("Hnext" with "[//] Ha Hp").
  Qed.

  Lemma wps_mf_read e r f p q c m k Φ :
    has_layout_loc p (it_layout i32) -> readable r c ->
    loc_in_bounds (ucs_advance p 1) 0 -∗
    pointer_word (mf_iter f) p -∗ p ↦{q} i2v c i32 -∗ mf_ch f ↦|it_layout u32| -∗
    pointer_word (mf_peak f) m -∗ integer_field m u32 k -∗
    (pointer_word (mf_iter f) (ucs_advance p 1) -∗ p ↦{q} i2v c i32 -∗
      integer_field (mf_ch f) u32 (as_word c) -∗
      pointer_word (mf_peak f) m -∗ integer_field m u32 k -∗
      WPs Goto (if decide (k < as_word c) then "#5" else "#8")
        {{ mf_blocks e r f, mf_post f Φ }}) -∗
    WPs Goto "#2" {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    iIntros (Hp Hc) "#Hb Hi Hsrc Hch Hm Hval Hnext".
    iApply (wps_goto _ _ _ _ (mf_read_lookup e r f)). iNext. rewrite /mf_read.
    wps_bind. iApply (wp_fw_load _ _ _ _ _ _ Hp Hc with "Hi Hsrc"). iIntros "Hi Hsrc".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ (as_word_range _ (proj1 Hc))).
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hch"). iIntros "Hch".
    iApply (wps_ucs_move _ _ LongWidth 1 _ _ _ ltac:(done) with "Hb Hi"). iIntros "Hi".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hch"). iIntros (x Hx) "Hch".
    iApply wp_right_operand. iApply (wp_read_pointed with "Hm Hval"). iIntros (y Hy) "Hm Hval".
    iApply (wp_int_gt _ _ _ (as_word c) k); [done|done|]. iNext.
    iSpecialize ("Hnext" with "Hi Hsrc Hch Hm Hval"). case_decide.
    - rewrite bool_decide_true; last lia. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last lia. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  Lemma wps_mf_update e r f m k u Φ :
    integer_field (mf_ch f) u32 u -∗ pointer_word (mf_peak f) m -∗ integer_field m u32 k -∗
    (integer_field (mf_ch f) u32 u -∗ pointer_word (mf_peak f) m -∗ integer_field m u32 u -∗
      WPs Goto (if decide (u ≤ 1114111) then "#7" else "#6")
        {{ mf_blocks e r f, mf_post f Φ }}) -∗
    WPs Goto "#5" {{ mf_blocks e r f, mf_post f Φ }}.
  Proof.
    iIntros "Hch Hm Hval Hnext".
    iApply (wps_goto _ _ _ _ (mf_update_lookup e r f)). iNext. rewrite /mf_update.
    wps_bind. iApply (wp_read_integer with "Hch"). iIntros (x Hx) "Hch".
    wps_bind. iApply (read_cursor with "Hm"). iIntros "Hm".
    iDestruct (forget_integer with "Hval") as "Hval".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hx with "Hval"). iIntros "Hval".
    wps_bind. iApply wp_left_operand. iApply (wp_read_pointed with "Hm Hval").
    iIntros (v Hv) "Hm Hval". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1114111 u32) 1114111); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ u 1114111); [done|done|]. iNext.
    iSpecialize ("Hnext" with "Hch Hm Hval"). case_decide.
    - rewrite bool_decide_false; last lia. by iApply (wps_if _ _ _ _ _ _ _ 0).
    - rewrite bool_decide_true; last lia. by iApply (wps_if _ _ _ _ _ _ _ 1).
  Qed.
End ScanStep.
