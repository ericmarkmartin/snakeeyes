From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Allocate UnicodeAllocation
  FromWideWord FromWideScanFrame FromWideFrame FromWideMaximum.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fw_construct e f :=
  (Call (Val (fw_new e)) [@{expr}
    (use{IntOp i64} (Val (ff_size f))) -{IntOp i64,IntOp i64} (use{IntOp i64} (Val (ff_pairs f)));
    use{IntOp u32} (Val (ff_max f))])%E.

Section Allocate.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  Definition fw_constructor e s Φ K :=
    (∀ v u, ⌜val_to_Z v i64 = Some (character_count s)⌝ -∗
      ⌜val_to_Z u u32 = Some (wide_peak s)⌝ -∗
      WP Call (Val (fw_new e)) [Val v; Val u] {{ unicode_space (Φ (val_of_loc NULL_loc)) K }})%I.

  Definition fw_record f p h s :=
    (fw_args f p (character_count s) ∗ pointer_word (ff_dst f) h ∗
      ff_max f ↦|it_layout u32| ∗ ff_pairs f ↦|it_layout i64| ∗ fw_workers f)%I.

  (* The four-byte build leaves num_surrogates at zero. The subtraction
     still runs on the exact value loaded from its stack slot. *)
  Lemma wp_fw_construct e f s Φ K (Ψ : val -> iProp Σ) :
    integer_field (ff_size f) i64 (character_count s) -∗
    integer_field (ff_pairs f) i64 0 -∗ integer_field (ff_max f) u32 (wide_peak s) -∗
    fw_constructor e s Φ K -∗
    (∀ v, integer_field (ff_size f) i64 (character_count s) -∗
      ff_max f ↦|it_layout u32| -∗ ff_pairs f ↦|it_layout i64| -∗
      unicode_space (Φ (val_of_loc NULL_loc)) K v -∗ Ψ v) -∗
    WP fw_construct e f {{ Ψ }}.
  Proof.
    iIntros "Hn Hp Hm Hnew Hnext". rewrite /fw_construct.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_left_operand. iApply (wp_read_integer with "Hn"). iIntros (x Hx) "Hn".
    iApply wp_right_operand. iApply (wp_read_integer with "Hp"). iIntros (y Hy) "Hp".
    iApply (wp_int_arithop _ _ _ _ (character_count s) 0 (character_count s));
      [done|done|by rewrite /int_arithop_result Z.sub_0_r|exact (val_to_Z_in_range _ _ _ Hx)|].
    iIntros (v Hv). iNext. have Hval := val_to_of_Z _ _ _ _ Hv.
    iApply (wp_read_integer with "Hm"). iIntros (u Hu) "Hm".
    iDestruct (forget_integer with "Hp") as "Hp". iDestruct (forget_integer with "Hm") as "Hm".
    iApply (wp_wand with "(Hnew [//] [//])"). iIntros (r) "Hout".
    by iApply ("Hnext" with "Hn Hm Hp Hout").
  Qed.

  Lemma wps_fw_allocate e r f p s Φ K :
    fw_args f p (character_count s) -∗ fw_measured f s -∗ p ↦ units Wide s -∗
    fw_constructor e s Φ K -∗
    (∀ h, fw_record f p h s -∗ p ↦ units Wide s -∗ K h -∗
      WPs Goto "#6" {{ fw_blocks e r f, fw_post f (λ v, p ↦ units Wide s ∗ Φ v) }}) -∗
    WPs Goto "#5" {{ fw_blocks e r f, fw_post f (λ v, p ↦ units Wide s ∗ Φ v) }}.
  Proof.
    iIntros "[Ha Hn] (Hd & Hm & Hp & Hwork) Hsrc Hnew Hnext".
    fw_jump r. wps_bind.
    iApply (wp_fw_construct with "Hn Hp Hm Hnew"). iIntros (v) "Hn Hm Hp Hout".
    iApply (wps_unicode_space_left with "Hd Hout"). iSplit.
    - iIntros "Hd HΦ". fw_jump r. iApply wps_return.
      by iApply (fw_forget f p (character_count s) (λ v, (p ↦ units Wide s ∗ Φ v)%I) NULL_loc with "[$Ha $Hn] [$Hd $Hm $Hp $Hwork] [$Hsrc $HΦ]").
    - iIntros (h) "Hd Hready". fw_jump r.
      by iApply ("Hnext" with "[$Ha $Hn $Hd $Hm $Hp $Hwork] Hsrc Hready").
  Qed.
End Allocate.
