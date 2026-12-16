From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Ternary.
From SnakeEyes.CPython Require Import ArgumentFrame UnicodeFromCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition stateful_call (api p : loc) (iv : val) (errors consumed : loc) :=
  Call (Val api) [Val p; Val iv; Val errors; Val consumed].

Definition utf8_core (api p : loc) (iv : val) (errors consumed : loc) :=
  Call (Val api) [Val p; Val iv; Val (i2v 0 u32); Val errors; Val consumed].

Section Decode.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The enum argument is _Py_ERROR_UNKNOWN, checked as a four-byte
     unsigned zero. A non-NULL consumed pointer is forwarded verbatim. *)
  Theorem wp_PyUnicode_DecodeUTF8Stateful api core p iv n errors consumed Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    WP utf8_core core p iv errors consumed {{ Φ }} -∗
    WP stateful_call api p iv errors consumed {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hnext".
    iApply (wp_argument_frame [("s", PtrOp); ("size", IntOp i64);
      ("errors", PtrOp); ("consumed", PtrOp)] _ api
      [val_of_loc p; iv; val_of_loc errors; val_of_loc consumed] with "Hfn");
      [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & _)".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
    iApply (wp_int_local with "Hb"); [done|exact Hi|]. iIntros "Hb".
    iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
    iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
    iApply (wp_ptr_local with "Hd"); first done. iIntros "Hd".
    iApply (wp_wand with "Hnext"). iIntros (v) "HΦ". iApply wps_return. by iFrame.
  Qed.

  Theorem wp_PyUnicode_DecodeUTF8 api stateful p iv n errors Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (impl_PyUnicode_DecodeUTF8 stateful) -∗
    WP stateful_call stateful p iv errors NULL_loc {{ Φ }} -∗
    WP call_three api p iv errors {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hnext".
    iApply (wp_argument_frame [("s", PtrOp); ("size", IntOp i64); ("errors", PtrOp)]
      _ api [val_of_loc p; iv; val_of_loc errors] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
    iApply (wp_int_local with "Hb"); [done|exact Hi|]. iIntros "Hb".
    iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc". iApply @wp_value.
    iApply (wp_wand with "Hnext"). iIntros (v) "HΦ". iApply wps_return. by iFrame.
  Qed.
End Decode.
