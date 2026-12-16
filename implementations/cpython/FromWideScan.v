From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Room UCS4Widen UCS4Start
  FromWideWord FromWideLoad FromWideLimit FromWideScanFrame FromWideScanLoop.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition mf_init f :=
  ((!{PtrOp} (Val (mf_pairs f))) <-{IntOp i64}
     UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32);
   (!{PtrOp} (Val (mf_peak f))) <-{IntOp u32}
     UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 0 i32);
   Val (mf_iter f) <-{PtrOp} use{PtrOp} (Val (mf_begin f));
   Goto "#1")%E.

Section Scan.
  Context `{!refinedcG Σ}.

  (* With a four-byte wchar_t the surrogate-pair counter stays at
     zero, even if the input contains adjacent high and low surrogates. *)
  Theorem wp_find_maxchar e r p s m n Φ :
    s ≠ [] -> has_layout_loc p (it_layout i32) -> Forall (readable r) s ->
    fntbl_entry (fw_max e) (fw_scanner e r) -∗
    p ↦ units Wide s -∗ m ↦|it_layout u32| -∗ n ↦|it_layout i64| -∗
    fw_checked e (wide_first_bad s)
      (p ↦ units Wide s -∗ integer_field m u32 (wide_last 0 s) -∗ integer_field n i64 0 -∗
        Φ (mf_status (wide_first_bad s))) -∗
    WP fw_scan (fw_max e) p (ucs_advance p (length s)) m n {{ Φ }}.
  Proof.
    iIntros (Hne Hp Hfit) "Hfn Hsrc Hm Hn Hnext".
    iApply (wp_max_frame with "Hfn"). iIntros (f) "(Ha & Hb & Hpeak & Hpairs & Hch & Hi)".
    iApply (wps_goto _ _ _ (mf_init f)); first by destruct r. iNext. rewrite /mf_init.
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    wps_bind. iApply (read_cursor with "Hpairs"). iIntros "Hpairs".
    iApply (wps_set_integer _ i64 (i2v 0 i64) 0 _ _ _ ltac:(done) with "Hn"). iIntros "Hn".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    wps_bind. iApply (read_cursor with "Hpeak"). iIntros "Hpeak".
    iApply (wps_set_integer _ u32 (i2v 0 u32) 0 _ _ _ ltac:(done) with "Hm"). iIntros "Hm".
    wps_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wps_set_word with "Hi"). iIntros "Hi".
    iDestruct "Hsrc" as "[Hkeep Hsrc]".
    iApply (wps_mf_loop _ _ _ _ _ _ _ 0 _ _ (fw_live_start p _ _ Hne) Hp Hfit
      ltac:(by split) with "Hkeep Hsrc Hi Hb Hpeak Hch Hm").
    iApply (fw_checked_wand with "Hnext"). iIntros "Hfinish Hkeep Hsrc (Hi & Hb & Hpeak & Hch) Hm".
    iDestruct (forget_word with "Ha") as "Ha". iDestruct (forget_word with "Hpairs") as "Hpairs".
    iCombine "Hkeep Hsrc" as "Hsrc". iSpecialize ("Hfinish" with "Hsrc Hm Hn"). by iFrame.
  Qed.
End Scan.
