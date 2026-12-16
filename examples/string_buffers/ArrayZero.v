From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Indexed Branch TwoArgs.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy ArrayFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.
  Implicit Types (Err : iProp Σ) (K : loc -> iProp Σ).

  Definition array_zero_post Err K v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ Err) ∨
      ∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗ K p)%I.

  Definition array_zero_work zero i K p :=
    (if bool_decide (i ≠ 0) then WP call_ptr zero p {{ _, K p }} else K p)%I.

  Lemma wps_array_return new zero a b c v p (Φ : val -> iProp Σ) :
    val_to_loc v = Some p -> has_layout_loc c void* ->
    a ↦|void*| -∗ b ↦|it_layout i64| -∗ c ↦ v -∗ Φ v -∗
    WPs Goto "#1" {{ indexed_blocks (impl_client_array_zero new zero) "input" "length" a b [c],
      indexed_post (impl_client_array_zero new zero) a b [c] Φ }}.
  Proof.
    iIntros (Hv Hc) "Ha Hb Hc Hout". copy_jump. wps_bind.
    iApply (wp_saved_array _ _ _ _ Hc Hv with "Hc"). iIntros "Hc". iApply wps_return.
    rewrite /indexed_post /indexed_locals /=. iFrame "Ha Hb Hout".
    iSplitL; last done. iExists v. iFrame. iSplit; last done. iPureIntro. apply val_to_loc_length; eauto.
  Qed.

  Theorem wp_array_zero client new zero src iv i Err K :
    val_to_Z iv i64 = Some i ->
    fntbl_entry client (impl_client_array_zero new zero) -∗
    WP call_index new src iv {{ array_created Err (array_zero_work zero i K) }} -∗
    WP call_index client src iv {{ array_zero_post Err K }}.
  Proof.
    iIntros (Hi) "Hfn Hnew".
    iApply (wp_indexed_frame (impl_client_array_zero new zero)
      "input" "length" _ _ _ _ _ eq_refl eq_refl Hi with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|c [|? ?]]; try discriminate.
    iDestruct "Hlocals" as "[Hc _]". copy_jump.
    iApply (wps_array_create _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hi
      with "Ha Hb Hc Hnew"). iSplit.
    - iIntros (v [Hv Hc]) "Ha Hb Hc Herr". copy_jump.
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      iApply (wps_array_return _ _ _ _ _ _ _ _ Hv Hc with "Ha Hb Hc"). iLeft. by iFrame.
    - iIntros (p [Hp Hc]) "Ha Hb Hc Hzero". copy_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      iApply wps_if; first exact Hi. rewrite /array_zero_work.
      destruct (bool_decide (i ≠ 0)).
      + copy_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
        iApply (wp_wand with "Hzero"). iIntros (u) "Hok".
        iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
        iApply (wps_array_return _ _ _ _ _ _ _ _ (val_to_of_loc p) Hc with "Ha Hb Hc").
        iRight. iExists p. by iFrame.
      + copy_jump.
        iApply (wps_array_return _ _ _ _ _ _ _ _ (val_to_of_loc p) Hc with "Ha Hb Hc").
        iRight. iExists p. by iFrame.
  Qed.
End Zero.
