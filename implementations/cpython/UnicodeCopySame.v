From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell UnicodeCopyCode UnicodeCopyFrame
  UnicodeCopyRegisters UnicodeFastCopy UnicodeCopyBytes UnicodeCopyUnchecked.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section SameWidth.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Definition cc_same e dst i src j n R :=
    (∃ width x y P Q, cc_view e src width y P ∗ cc_view e dst width x Q ∗
      P ∗ Q ∗ (P -∗ Q -∗ cc_span e x i y j width n R))%I.

  Lemma wps_cc_same e s dst i src j n R :
    cc_args_at s dst i src j n 0 -∗ cc_temps e s -∗ cc_same e dst i src j n R -∗
    WPs Goto "#1" {{ cc_blocks e s, cc_post e s (λ _, R) }}.
  Proof.
    iIntros "(Hd & Hi & Hs & Hj & Hn & Hcheck) Hlocals
      (%width & %x & %y & %P & %Q & Hsource & Hdest & HP & HQ & Hnext)".
    iDestruct (cc_registers_open with "Hlocals") as "[[Hfrom Hto] Hback]".
    cc_jump. iApply (wps_cc_side with "Hsource Hs Hfrom HP").
    iIntros "Hs [Hfy Hy] HP". iApply (wps_cc_side with "Hdest Hd Hto HQ").
    iIntros "Hd [Htx Hx] HQ".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hfy"). iIntros (v Hv) "Hfy".
    iApply wp_right_operand. iApply (wp_read_integer with "Htx"). iIntros (w Hw) "Htx".
    iApply (wp_int_eq _ _ _ _ _ _ Hv Hw). iNext. rewrite bool_decide_eq_true_2; last done.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply (wps_cc_direct e s dst i src j n width x y R with
      "[$Hd $Hi $Hs $Hj $Hn $Hcheck $Hfy $Hy $Htx $Hx] Hback").
    by iApply ("Hnext" with "HP HQ").
  Qed.

  (* Return before touching the headers for count zero. For a positive
     count the two concrete kind reads have to agree. *)
  Theorem wp_fast_same api e dst iv i src jv j nv n R :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z nv i64 = Some n ->
    0 ≤ n ->
    fntbl_entry api (impl__PyUnicode_FastCopyCharacters (cc_worker e)) -∗
    fntbl_entry (cc_worker e) (cc_body e) -∗
    (if decide (n = 0) then R else cc_same e dst i src j n R) -∗
    WP fast_call api dst iv src jv nv {{ _, R }}.
  Proof.
    iIntros (Hi Hj Hn Hnonneg) "Hapi Hworker Hcopy".
    iApply (wp__PyUnicode_FastCopyCharacters _ e _ _ _ _ _ _ _ _ _ Hi Hj Hn with "Hapi").
    iApply (wp_cc_frame _ _ _ _ _ _ _ _ _ _ 0 _ Hi Hj Hn with "Hworker"); first done.
    iIntros (s) "Hargs Hs". iApply (wps_cc_count with "Hargs Hs"). iSplit.
    - iIntros (Hz). by rewrite decide_True.
    - iIntros (Hnz) "Hargs Hs". rewrite decide_False; last done.
      by iApply (wps_cc_same with "Hargs Hs Hcopy").
  Qed.
End SameWidth.
