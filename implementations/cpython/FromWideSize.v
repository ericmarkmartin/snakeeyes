From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import IntegerCell TruthOps WcslenModel WideCharStorage WideCharNul
  FromWideWord FromWideScanFrame FromWideFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma wide_prefix_clean s : ¬ List.In 0 s -> wide_prefix s = character_count s.
Proof.
  intros Hclean. apply wide_prefix_full.
  destruct (existsb (Z.eqb 0) s) eqn:H; last done. exfalso.
  apply existsb_exists in H as (c & Hin & Hzero). apply Z.eqb_eq in Hzero.
  subst c. done.
Qed.

Section Size.
  Context `{!refinedcG Σ}.

  Lemma fw_terminated_range p q s :
    p ↦{q} units Wide (terminated s) -∗
    ⌜character_count s ∈ u64 ∧ character_count s ∈ i64⌝.
  Proof.
    iIntros "Hsrc". iDestruct (heap_mapsto_loc_in_bounds with "Hsrc") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo Hhi].
    iPureIntro. change (1 ≤ p.2) in Hlo.
    have Hmax : max_alloc_end = 18446744073709551614 by vm_compute.
    rewrite Hmax units_length Nat2Z.inj_mul in Hhi.
    change (p.2 + 4 * character_count (terminated s) ≤ 18446744073709551614) in Hhi.
    rewrite terminated_count in Hhi.
    change (0 ≤ character_count s ≤ 2^64-1 ∧ -2^63 ≤ character_count s ≤ 2^63-1).
    rewrite /character_count in Hhi |- *. lia.
  Qed.

  Lemma fw_unpack p n s :
    source p n (Some s) -∗
    ⌜has_layout_loc p (it_layout i32) ∧ Forall (λ c, c ∈ i32) s⌝ ∗
      p ↦ units Wide s ∗ (p ↦ units Wide s -∗ source p n (Some s)).
  Proof.
    iIntros "[(%Hnz & %Hp & %Hfit) Hsrc]". iSplit; first done.
    rewrite /source. case_decide.
    - have Hbytes : units Wide (terminated s) = (units Wide s ++ units Wide [0])%list
        by rewrite /terminated /units flat_map_app.
      rewrite Hbytes heap_mapsto_app. iDestruct "Hsrc" as "[$ Htail]". iIntros "Hsrc". by iFrame.
    - iFrame. iIntros "Hsrc". by iFrame.
  Qed.

  Lemma wps_fw_length_test e r f n Φ :
    integer_field (ff_size f) i64 n -∗
    (integer_field (ff_size f) i64 n -∗
      WPs Goto (if decide (n = -1) then "#43" else "#44")
        {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#1" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros "Hn Hnext". fw_jump r. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn". iApply wp_right_operand.
    iApply wp_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n (-1)); [done|done|]. iNext.
    iSpecialize ("Hnext" with "Hn"). case_decide.
    - rewrite bool_decide_true; last done. by iApply (wps_if _ _ _ _ _ _ _ 1).
    - rewrite bool_decide_false; last done. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  (* The C contract supplies a sentinel only for size -1. A counted
     input may occupy an entire allocation, without a trailing unit. *)
  Lemma wps_fw_length e r f p n s Φ :
    input_ok (Some s) n -> wcslen_spec (fw_size e) -∗
    fw_args f p n -∗ source p n (Some s) -∗
    (fw_args f p (character_count s) -∗ source p n (Some s) -∗
      WPs Goto "#2" {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto "#1" {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hinput) "#Hstrlen [Ha Hn] Hsrc Hnext".
    iApply (wps_fw_length_test with "Hn"). iIntros "Hn". destruct Hinput as [->|[-> Hclean]].
    - rewrite decide_False; last by rewrite /character_count; lia.
      fw_jump r. by iApply ("Hnext" with "[$Ha $Hn] Hsrc").
    - fw_jump r. wps_bind. iApply wp_operand.
      iDestruct "Hsrc" as "[(%Hnz & %Hp & %Hfit) Hsrc]".
      iDestruct (fw_terminated_range with "Hsrc") as %[Hu Hi].
      iDestruct "Ha" as "[%Ha Ha]". iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof ("Hstrlen" $! p _ s with "[] Hsrc") as "Hrun"; first done.
      iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hsrc]".
      rewrite (wide_prefix_clean _ Hclean) in Hv.
      iApply (wp_integer_cast _ _ _ _ _ Hv Hi). iIntros (u Hval).
      iDestruct (forget_integer with "Hn") as "Hn".
      iApply (wps_set_integer _ _ _ _ _ _ _ Hval with "Hn"). iIntros "Hn".
      iApply ("Hnext" with "[$Ha $Hn] [Hsrc]"); first done.
      by iFrame.
  Qed.
End Size.
