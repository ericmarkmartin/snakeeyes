From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch WideText.
From SnakeEyes.CPython Require Import IntegerCell Probe UCS4Widen
  FromWideWord FromWideLoad FromWideScanFrame FromWideFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_hit c rest :=
  (bool_decide (character_count (c :: rest) = 1) && bool_decide (as_word c < 256))%bool.

Lemma fw_hit_ok c rest :
  c ∈ i32 -> fw_hit c rest = true -> rest = [] ∧ c ∈ u8 ∧ codepoint c.
Proof.
  intros Hc. rewrite /fw_hit andb_true_iff !bool_decide_eq_true /character_count length_cons.
  intros [Hlen Hsmall]. have Hvalid := proj1 (as_word_valid _ Hc) ltac:(lia).
  rewrite (as_word_identity _ Hvalid) in Hsmall. split.
  - apply nil_length_inv. lia.
  - split; last done. change (0 ≤ c ≤ 255). destruct Hvalid. lia.
Qed.

Definition fw_single f r :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) (IntOp i64) (IntOp i64) (use{IntOp i64} (Val (ff_size f)))%E
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))
    (BinOp (LtOp i32) (IntOp u32) (IntOp u32) (fw_load (ff_in f) r)
      (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 256 i32))).

Section Shortcuts.
  Context `{!refinedcG Σ}.

  Lemma wps_fw_empty e r f p n Φ :
    fw_args f p n -∗ fw_space f -∗
    (if decide (n = 0) then WP Call (Val (fw_empty e)) [] {{ Φ }}
     else fw_args f p n -∗ fw_space f -∗ WPs Goto "#3" {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#2" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros "[Ha Hn] Hspace Hnext". fw_jump r. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext. case_decide.
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      fw_jump r. fw_jump r. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (x) "HΦ". iApply wps_return.
      by iApply (fw_forget f p n with "[$Ha $Hn] Hspace HΦ").
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      fw_jump r. by iApply ("Hnext" with "[$Ha $Hn] Hspace").
  Qed.

  Lemma read_fw_hit r f p c rest :
    has_layout_loc p (it_layout i32) -> readable r c ->
    ⊢ reads_flag (fw_args f p (character_count (c :: rest)) ∗ p ↦ i2v c i32)
      (fw_single f r) (fw_hit c rest).
  Proof.
    iIntros (Hp Hc). iApply flag_and.
    - iIntros "!>" (Φ) "([Ha Hn] & Hsrc) Hnext".
      iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ (character_count (c :: rest)) 1); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Ha $Hn $Hsrc]"). by rewrite i2v_bool_Some.
    - iIntros "!> _ !>" (Φ) "([Ha Hn] & Hsrc) Hnext".
      iApply wp_left_operand. iApply (wp_fw_load _ _ _ _ _ _ Hp Hc with "Ha Hsrc"). iIntros "Ha Hsrc".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 256 u32) 256); [done|done|]. iNext.
      have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ (as_word_range _ (proj1 Hc))).
      iApply (wp_int_lt _ _ _ (as_word c) 256); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Ha $Hn $Hsrc]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wps_fw_hit e r f p c rest Φ :
    has_layout_loc p (it_layout i32) -> readable r c ->
    fw_args f p (character_count (c :: rest)) -∗ p ↦ units Wide (c :: rest) -∗
    (fw_args f p (character_count (c :: rest)) -∗ p ↦ units Wide (c :: rest) -∗
      WPs Goto (if fw_hit c rest then "#36" else "#4") {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#3" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hp Hc) "Hargs Hsrc Hnext".
    iApply (wps_goto _ _ _ (if{IntOp i32, Some "#4"}: fw_single f r
      then Goto "#36" else Goto "#37")%E); first by destruct r. iNext.
    iEval (rewrite fw_split) in "Hsrc". iDestruct "Hsrc" as "[Hc Hrest]".
    wps_bind. iApply (read_fw_hit _ _ _ _ rest Hp Hc with "[$Hargs $Hc]").
    iIntros (v Hv) "[Hargs Hc]". iSpecialize ("Hnext" with "Hargs [Hc Hrest]").
    { rewrite fw_split. by iFrame. }
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct (fw_hit c rest); first done.
    fw_jump r. done.
  Qed.
  Lemma wps_fw_latin e r f p c Φ :
    has_layout_loc p (it_layout i32) -> c ∈ i32 -> c ∈ u8 ->
    fw_args f p 1 -∗ fw_space f -∗ p ↦ units Wide [c] -∗
    (p ↦ units Wide [c] -∗ WP Call (Val (fw_latin e)) [Val (i2v c u8)] {{ Φ }}) -∗
    WPs Goto "#36" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hp Hc Hbyte) "[Ha Hn] Hspace Hsrc Hnext".
    have Heq : units Wide [c] = i2v c i32 by rewrite /units /= app_nil_r.
    rewrite Heq. fw_jump r. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_fw_unit _ _ _ _ _ Hp Hc with "Ha Hsrc"). iIntros "Ha Hsrc".
    have Hraw := unit_encoded _ _ Hc.
    iApply (wp_cast_int _ _ (i2v c u8) c); first exact (val_to_of_Z _ _ _ _ Hraw).
    { rewrite (val_of_Z_to_prov _ _ _ _ Hraw). by apply unit_encoded. }
    iNext. iApply (wp_wand with "(Hnext Hsrc)"). iIntros (v) "HΦ". iApply wps_return.
    by iApply (fw_forget f p 1 with "[$Ha $Hn] Hspace HΦ").
  Qed.
End Shortcuts.
