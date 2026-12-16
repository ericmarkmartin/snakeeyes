From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Room UCS4Widen
  FromWideWord FromWideLoad FromWideScanFrame FromWideScanBranch FromWideScanLoop
  FromWideScan FromWideFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_find e f :=
  (Call (Val (fw_max e)) [@{expr} use{PtrOp} (Val (ff_in f));
    (use{PtrOp} (Val (ff_in f))) at_offset{it_layout i32,PtrOp,IntOp i64}
      (use{IntOp i64} (Val (ff_size f))); Val (ff_max f); Val (ff_pairs f)])%E.

Section Maximum.
  Context `{!refinedcG Σ}.

  Lemma wp_fw_find e r f p s (Φ : val -> iProp Σ) :
    s ≠ [] -> has_layout_loc p (it_layout i32) -> Forall (readable r) s ->
    fntbl_entry (fw_max e) (fw_scanner e r) -∗
    fw_args f p (character_count s) -∗ p ↦ units Wide s -∗
    ff_max f ↦|it_layout u32| -∗ ff_pairs f ↦|it_layout i64| -∗
    fw_checked e (wide_first_bad s)
      (fw_args f p (character_count s) -∗ p ↦ units Wide s -∗
       integer_field (ff_max f) u32 (wide_last 0 s) -∗ integer_field (ff_pairs f) i64 0 -∗
       Φ (mf_status (wide_first_bad s))) -∗
    WP fw_find e f {{ Φ }}.
  Proof.
    iIntros (Hne Hp Hfit) "Hfn [Ha Hb] Hsrc Hm Hn Hnext".
    iDestruct (fw_bounds _ _ _ _ (Nat.le_refl _) with "Hsrc") as "#Hend".
    rewrite /fw_find. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply wp_left_operand. iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ p _ _ (character_count s) (it_layout i32) with "Hend");
      [apply val_to_of_loc|done|]. iNext. iApply @wp_value. iApply @wp_value.
    iApply (wp_find_maxchar _ _ _ _ _ _ _ Hne Hp Hfit with "Hfn Hsrc Hm Hn").
    iApply (fw_checked_wand with "Hnext"). iIntros "Hfinish Hsrc Hm Hn".
    by iApply ("Hfinish" with "[$Ha $Hb] Hsrc Hm Hn").
  Qed.

  Definition fw_measured f s :=
    (ff_dst f ↦|void*| ∗ integer_field (ff_max f) u32 (wide_peak s) ∗
      integer_field (ff_pairs f) i64 0 ∗ fw_workers f)%I.

  Definition fw_assessed e r f p s Φ :=
    match wide_first_bad s with
    | Some c => fw_range e c (p ↦ units Wide s -∗ Φ (val_of_loc NULL_loc))
    | None => (fw_args f p (character_count s) -∗ p ↦ units Wide s -∗ fw_measured f s -∗
        WPs Goto "#5" {{ fw_blocks e r f, fw_post f Φ }})%I
    end.

  Lemma wps_fw_maximum e r f p s Φ :
    s ≠ [] -> has_layout_loc p (it_layout i32) -> Forall (readable r) s ->
    fntbl_entry (fw_max e) (fw_scanner e r) -∗
    fw_args f p (character_count s) -∗ fw_space f -∗ p ↦ units Wide s -∗
    fw_assessed e r f p s Φ -∗
    WPs Goto "#4" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hne Hp Hfit) "Hfn Hargs (Hd & Hm & Hn & Hwork) Hsrc Hnext".
    fw_jump r. wps_bind. iApply wp_left_operand.
    iApply (wp_fw_find _ _ _ _ _ _ Hne Hp Hfit with "Hfn Hargs Hsrc Hm Hn").
    rewrite /fw_assessed /wide_last. destruct (wide_first_bad s) as [bad|] eqn:Hbad.
    - iApply (fw_checked_wand e (Some bad) with "Hnext"). iIntros "Hfinish Hargs Hsrc Hm Hn".
      iApply wp_right_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ (-1) (-1)); [done|done|]. iNext. rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. fw_jump r. iApply wps_return.
      iDestruct (forget_integer with "Hm") as "Hm". iDestruct (forget_integer with "Hn") as "Hn".
      by iApply (fw_forget with "Hargs [$Hd $Hm $Hn $Hwork] (Hfinish Hsrc)").
    - iIntros "Hargs Hsrc Hm Hn". iApply wp_right_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ 0 (-1)); [done|done|]. iNext. rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. fw_jump r.
      have [[Hlo _] _] := wide_peak_bound _ (proj1 (wide_no_bad s) Hbad).
      iEval (rewrite (Z.max_r _ _ Hlo)) in "Hm".
      by iApply ("Hnext" with "Hargs Hsrc [$Hd $Hm $Hn $Hwork]").
  Qed.
End Maximum.
