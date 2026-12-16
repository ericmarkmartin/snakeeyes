From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Stack BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import TypeError BufferMethods BufferGetFrame BufferGet BufferCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition missing_buffer_error env :=
  {| te_class := get_type_cell env; te_type := get_type env; te_report := get_type_error env |}.

Section Selected.
  Context `{!refinedcG Σ}.

  (* Return the whole method loan before entering the selected slot.
     Its implementation may change other live views or raise. *)
  Lemma wp_get_selected env api h p v flags fn P (Φ : val -> iProp Σ) :
    int_value v flags -> bad_flags flags = false ->
    fntbl_entry api (get_body env) -∗ fntbl_entry (get_type env) impl_Py_TYPE -∗
    buffer_loan h "bf_getbuffer" (Some fn) P -∗
    (P -∗ WP get_call (fn_loc fn) (h,p,v) {{ r, ⌜is_Some (val_to_Z r i32)⌝ ∗ Φ r }}) -∗
    WP get_call api (h,p,v) {{ Φ }}.
  Proof.
    iIntros (Hv Hflags) "Hapi Htype Hloan Hnext".
    iApply (wp_get_frame env api h p v flags _ Hv with "Hapi"). iIntros (frame Hl) "Hstack".
    iApply (wps_get_flags _ _ _ _ _ _ _ Hl Hv with "Hstack"). iIntros "Hstack".
    rewrite Hflags. by iApply (wps_select_get _ _ _ _ _ _ _ _ _ Hl Hv
      with "Htype Hstack Hloan Hnext").
  Qed.

  Definition get_missing_fields env h Q :=
    buffer_loan h "bf_getbuffer" None
      (type_error_fields (missing_buffer_error env) (get_format env) bytes_required h Q).

  (* With no getbuffer slot the diagnostic does not receive the
     descriptor. Its caller can frame all 80 original bytes, including
     an initialized length sentinel and uninitialized other fields. *)
  Lemma wp_get_missing env api h p v flags Q :
    int_value v flags -> bad_flags flags = false ->
    fntbl_entry api (get_body env) -∗ fntbl_entry (get_type env) impl_Py_TYPE -∗
    get_missing_fields env h Q -∗
    WP get_call api (h,p,v) {{ r, ⌜int_value r (-1)⌝ ∗ Q }}.
  Proof.
    iIntros (Hv Hflags) "Hapi #Htype Hloan".
    iApply (wp_get_frame env api h p v flags _ Hv with "Hapi"). iIntros (frame Hl) "Hstack".
    iApply (wps_get_flags _ _ _ _ _ _ _ Hl Hv with "Hstack"). iIntros "Hstack".
    rewrite Hflags. iApply (wps_select_get _ _ _ _ _ _ _ _ _ Hl Hv with "Htype Hstack Hloan").
    iIntros "Herror [Ha Hrest]".
    iPoseProof (wp_type_error_expr (missing_buffer_error env) (get_format env)
      bytes_required _ h Q (proj1 Hl) with "Htype Ha Herror") as "Hcall".
    get_jump. wps_bind. iApply (wp_wand with "Hcall"). iIntros (u) "[Ha HQ]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. iApply (finish_get _ _ _ _ _ _ _ Hl Hv with "[$Ha $Hrest]"). by iFrame.
  Qed.
End Selected.
