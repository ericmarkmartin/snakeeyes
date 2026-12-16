From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Forward WideText.
From SnakeEyes.CPython Require Import WideCharFrame WideCharCall WideCharCheck WideCharRow WideCharInto.
From SnakeEyes.Examples.WideText Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Known.
  Context `{!refinedcG Σ}.

  Definition wchar_object e links h path width s :=
    (wc_status h (Some true) ∗ wc_row e links h path width s)%I.

  (* A known Unicode receiver gives a direct success theorem with no
     error-reporting premises and no abstraction over heap ownership. *)
  Theorem wp_client_wide_known e links client api h path width s p cv cap old :
    val_to_Z cv i64 = Some cap -> wide_allowed (present old) cap ->
    fntbl_entry client (impl_client_wide api) -∗ fntbl_entry api (wchar_export e false) -∗
    wa_checks e -∗ wchar_object e links h path width s -∗ target Wide p cap old [] -∗
    WP wide_transfer client h p cv {{ r, ⌜val_to_Z r i64 = Some (wa_result cap old s)⌝ ∗
      wchar_object e links h path width s ∗ target Wide p cap old (wa_written cap old s) }}.
  Proof.
    iIntros (Hcv Hcap) "Hclient Hapi Hchecks [Hstatus Hrow] Htarget".
    iApply (wp_forward [("receiver",PtrOp); ("output",PtrOp); ("size",IntOp i64)]
      client api [val_of_loc h; val_of_loc p; cv] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_wchar_frame _ _ _ _ _ _ _ Hcv with "Hapi"). iIntros (f) "Hargs".
    iApply (wps_wa_check with "Hchecks Hstatus Hargs"). iIntros "Hstatus Hargs".
    iApply (wps_wa_into _ _ _ _ _ _ _ _ _ _ _ Hcap with "Hargs Hrow Htarget").
    iIntros (r Hr) "Hrow Htarget". by iFrame.
  Qed.

  (* Feed the actual query result to the capacity argument of a second
     generated call. The returned count excludes the copied terminator. *)
  Theorem wp_client_wide_query_copy e links client api h path width s p cv cap old :
    val_to_Z cv i64 = Some cap ->
    fntbl_entry client (impl_client_wide api) -∗ fntbl_entry api (wchar_export e false) -∗
    wa_checks e -∗ wchar_object e links h path width s -∗
    target Wide p (character_count s + 1) (Some old) [] -∗
    WP wide_transfer client h NULL_loc cv {{ size,
      ⌜val_to_Z size i64 = Some (character_count s + 1)%Z⌝ ∗
      WP wide_transfer client h p size {{ r, ⌜val_to_Z r i64 = Some (character_count s)⌝ ∗
        wchar_object e links h path width s ∗
        target Wide p (character_count s + 1) (Some old) (terminated s) }} }}.
  Proof.
    iIntros (Hcv) "#Hclient #Hapi #Hchecks Hobj Htarget".
    iPoseProof (wp_client_wide_known e links client api h path width s NULL_loc cv cap None Hcv
      ltac:(done) with "Hclient Hapi Hchecks Hobj []") as "Hquery"; first done.
    iApply (wp_wand with "Hquery"). iIntros (size) "(%Hsize & Hobj & _)".
    iSplit; first done.
    have Hcap : wide_allowed true (character_count s + 1) by intros _; rewrite /character_count; lia.
    iPoseProof (wp_client_wide_known _ _ _ _ _ _ _ _ _ _ _ (Some old) Hsize Hcap
      with "Hclient Hapi Hchecks Hobj Htarget") as "Hcopy".
    iApply (wp_wand with "Hcopy"). iIntros (r) "(%Hr & Hobj & Htarget)".
    have [Hwritten Hcopied] := writes_full (character_count s + 1) s ltac:(lia).
    change (val_to_Z r i64 = Some (copied (character_count s + 1) s)) in Hr.
    rewrite Hcopied in Hr. rewrite -Hwritten. by iFrame.
  Qed.
End Known.
