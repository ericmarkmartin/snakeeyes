From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UnicodeSized
  BytesNewFrame BytesNewRow BytesNewAmount BytesLoan CStringLength BytesStringFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Scan.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* The scan yields an unsigned size. An oversized input takes the
     overflow diagnostic before the cast to Py_ssize_t. *)
  Theorem wp_bytes_string_scan d api scan src q bs Φ :
    byte0 ∉ bs ->
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    src ↦{q} terminated bs -∗
    (src ↦{q} terminated bs -∗
      if bool_decide (Z.of_nat (length bs) > bytes_limit) then
        WP text_set (bn_set d) (bn_overflow d) (bn_overflow_msg d) {{ _, Φ (val_of_loc NULL_loc) }}
      else ∀ a b c, pointer_word a src -∗ integer_field b u64 (Z.of_nat (length bs)) -∗
        c ↦|void*| -∗ WPs Goto "#1" {{ bytes_string_blocks d scan a b c, bytes_string_post a b c Φ }}) -∗
    WP call_ptr api src {{ Φ }}.
  Proof.
    iIntros (Hno) "Hfn #Hscan Hsrc Hnext".
    iDestruct (bytes_address with "Hsrc") as %Hnz.
    iApply (wp_bytes_string_frame with "Hfn"). iIntros (a b c) "Ha Hb Hc".
    bytes_new_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hscan [//] Hsrc)"). iIntros (v) "[%Hv Hsrc]".
    iApply (wps_store _ _ _ (IntOp u64) with "Hb"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hb) "Hb". wps_bind.
    iAssert (integer_field b u64 (Z.of_nat (length bs))) with "[Hb]" as "Hb".
    { iSplit; first done. iExists v. by iFrame. }
    iApply (wp_bytes_limit_test _ (length bs)). iApply (wp_read_integer with "Hb").
    iIntros (u Hu) "Hb". iSplit; first done.
    iPoseProof ("Hnext" with "Hsrc") as "Hnext". case_bool_decide.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_new_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (r) "Hfinal".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. bytes_new_jump.
      by iApply ("Hnext" with "Ha Hb Hc").
  Qed.

  Theorem wp_PyBytes_FromString_overflow d api scan src q bs (Err : iProp Σ) :
    byte0 ∉ bs -> Z.of_nat (length bs) > bytes_limit ->
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    src ↦{q} terminated bs -∗
    WP text_set (bn_set d) (bn_overflow d) (bn_overflow_msg d) {{ _, Err }} -∗
    WP call_ptr api src {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ src ↦{q} terminated bs ∗ Err }}.
  Proof.
    iIntros (Hno Htoo) "Hfn Hscan Hsrc Herr".
    iApply (wp_bytes_string_scan _ _ _ _ _ _ _ Hno with "Hfn Hscan Hsrc").
    rewrite bool_decide_true; last done. iIntros "Hsrc".
    iApply (wp_wand with "Herr"). iIntros (r) "Herr". by iFrame.
  Qed.
End Scan.
