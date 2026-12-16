From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Forward.
From SnakeEyes.CPython Require Import ArgumentFrame IntegerCell UnicodeCopyCode UnicodeCopyFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fast_call (api dst : loc) iv (src : loc) jv nv :=
  Call (Val api) [Val dst; Val iv; Val src; Val jv; Val nv].

Section Fast.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma wp__PyUnicode_FastCopyCharacters api e dst iv i src jv j nv n R :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z nv i64 = Some n ->
    fntbl_entry api (impl__PyUnicode_FastCopyCharacters (cc_worker e)) -∗
    WP cc_call e dst iv src jv nv (i2v 0 i32) {{ _, R }} -∗
    WP fast_call api dst iv src jv nv {{ _, R }}.
  Proof.
    iIntros (Hi Hj Hn) "Hfn Hnext".
    iApply (wp_argument_frame [("to", PtrOp); ("to_start", IntOp i64); ("from", PtrOp);
      ("from_start", IntOp i64); ("how_many", IntOp i64)] _ api
      [val_of_loc dst; iv; val_of_loc src; jv; nv] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hi & Hb & Hj & Hn & _)".
    cc_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
    iApply (wp_int_local with "Hi"); [done|exact Hi|]. iIntros "Hi".
    iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
    iApply (wp_int_local with "Hj"); [done|exact Hj|]. iIntros "Hj".
    iApply (wp_int_local with "Hn"); [done|exact Hn|]. iIntros "Hn". iApply @wp_value.
    iApply (wp_wand with "Hnext"). iIntros (v) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. by iFrame.
  Qed.

  Lemma wps_cc_count e s dst i src j n check (Φ : val -> iProp Σ) :
    cc_args_at s dst i src j n check -∗ cc_temps e s -∗
    ((⌜n = 0⌝ -∗ Φ (i2v 0 i32)) ∧
      (⌜n ≠ 0⌝ -∗ cc_args_at s dst i src j n check -∗ cc_temps e s -∗
        WPs Goto "#1" {{ cc_blocks e s, cc_post e s Φ }})) -∗
    WPs Goto "#0" {{ cc_blocks e s, cc_post e s Φ }}.
  Proof.
    iIntros "(Ha & Hi & Hb & Hj & Hn & Hc) Hs Hnext".
    cc_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext. case_bool_decide.
    - iDestruct "Hnext" as "[Hdone _]". iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      cc_jump. iApply wps_return. iFrame "Hs". iSplitL "Ha Hb Hi Hj Hn Hc".
      + by iApply (close_cc_args s dst i src j n check with "[$Ha $Hi $Hb $Hj $Hn $Hc]").
      + by iApply "Hdone".
    - iDestruct "Hnext" as "[_ Hdo]". iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      cc_jump. by iApply ("Hdo" with "[] [$Ha $Hi $Hb $Hj $Hn $Hc] Hs").
  Qed.

  (* Even a zero-length transfer is a genuine call through both
     bodies. It returns before reading either string header. *)
  Theorem wp_fast_empty api e dst iv i src jv j nv R :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z nv i64 = Some 0 ->
    fntbl_entry api (impl__PyUnicode_FastCopyCharacters (cc_worker e)) -∗
    fntbl_entry (cc_worker e) (cc_body e) -∗ R -∗
    WP fast_call api dst iv src jv nv {{ _, R }}.
  Proof.
    iIntros (Hi Hj Hn) "Hfn Hworker HR".
    iApply (wp__PyUnicode_FastCopyCharacters _ e _ _ _ _ _ _ _ _ _ Hi Hj Hn with "Hfn").
    iApply (wp_cc_frame _ _ _ _ _ _ _ _ _ _ 0 _ Hi Hj Hn with "Hworker"); first done.
    iIntros (s) "Hargs Hs". iApply (wps_cc_count with "Hargs Hs").
    iSplit; [by iIntros "_"|by iIntros (Hbad)].
  Qed.
End Fast.
