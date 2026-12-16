From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Stack Branch Ssize WideText.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells TruthOps UCS4Widen UCS4Request
  WideCharFrame WideCharCall WideCharRow WideCharStorage WideCharAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Produce.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition wa_counted f h p d s old :=
    (wa_ready f h p d s ∗ count_slot p old ∗
      owned (token MemDomain) Wide (val_of_loc d) (terminated s))%I.

  Lemma wps_wa_produce e links f h p d path width s old Φ :
    wc_row e links h path width s -∗ wa_ready f h p d s -∗
    ucs_alloc token (length (terminated s)) d -∗ count_slot p old -∗
    (wc_row e links h path width s -∗ wa_counted f h p d s old -∗
      WPs Goto (if present old then "#5" else "#6") {{ wa_blocks e f true, wa_post f true Φ }}) -∗
    WPs Goto "#3" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "Hrow (Ha & Hb & Hx & Hy) (%Hnz & Htoken & Hroom) Hout Hnext".
    iAssert (⌜character_count s < max_int i64⌝)%I as %Hbound;
      first by iDestruct "Hrow" as "[[$ _] _]".
    iAssert (⌜has_layout_loc d (it_layout i32)⌝)%I as %Hd; first by iDestruct "Hroom" as "[$ _]".
    wide_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha". iApply (read_cursor with "Hx"). iIntros "Hx".
    iApply (wp_wchar_count _ _ _ Hbound with "Hy"). iIntros (v Hv) "Hy".
    rewrite -terminated_count in Hv.
    iApply (wp_wchar_prefix _ _ _ _ _ _ _ [] _ _ _ (eq_sym (app_nil_r _)) Hv with "Hrow Hroom").
    iIntros "Hrow Hd". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iAssert (owned (token MemDomain) Wide (val_of_loc d) (terminated s))%I
      with "[Htoken Hd]" as "Howned".
    { iExists d. iFrame "Hd". rewrite units_length. iFrame.
      iPureIntro. split; first apply val_to_of_loc. done. }
    wps_bind. iApply wp_left_operand. iApply (read_cursor with "Hb"). iIntros "Hb".
    destruct old as [old|].
    - iDestruct "Hout" as "[%Hlayout Hout]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hout") as "#Hp".
      iDestruct (loc_in_bounds_ptr_in_range with "Hp") as %[Hlo _].
      change (1 ≤ p.2) in Hlo. have Hnz' : p ≠ NULL_loc by intros ->.
      iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
      rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply ("Hnext" with "Hrow [$Ha $Hb $Hx $Hy $Hout $Howned]"). done.
    - iDestruct "Hout" as %->. iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_false; last by intros H; apply H. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply ("Hnext" with "Hrow [$Ha $Hb $Hx $Hy $Howned]"). done.
  Qed.

  Lemma wps_wa_return e f h p d s Φ :
    wa_ready f h p d s -∗ Φ (val_of_loc d) -∗
    WPs Goto "#4" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hx & Hy) HΦ". wide_jump. wps_bind.
    iApply (read_cursor with "Hx"). iIntros "Hx".
    iDestruct (forget_word with "Hx") as "Hx". iDestruct (forget_integer with "Hy") as "Hy".
    iApply wps_return. by iApply (wa_forget f true h p 0 with "[$Ha $Hb $Hx $Hy] HΦ").
  Qed.

  Lemma wps_wa_count e f h p d s old Φ :
    wa_counted f h p d s (Some old) -∗
    (number p (character_count s) -∗ owned (token MemDomain) Wide (val_of_loc d) (terminated s) -∗
      Φ (val_of_loc d)) -∗
    WPs Goto "#5" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "((Ha & Hb & Hx & Hy) & Hout & Howned) Hnext". wide_jump. wps_bind.
    iApply (wp_read_integer with "Hy"). iIntros (v Hv) "Hy".
    wps_bind. iApply (read_cursor with "Hb"). iIntros "Hb".
    iDestruct (output_layout _ _ None with "Hout") as "Hout".
    iApply (wps_store _ _ _ (IntOp i64) with "Hout"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hp) "Hout".
    iApply (wps_wa_return _ _ h p d s with "[$Ha $Hb $Hx $Hy]").
    iApply ("Hnext" with "[Hout] Howned"). iExists v. by iFrame.
  Qed.
End Produce.
