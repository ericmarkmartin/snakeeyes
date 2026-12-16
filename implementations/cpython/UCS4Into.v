From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Forward WideText.
From SnakeEyes.CPython Require Import UCS4Code UCS4Entry UCS4Frame UCS4Worker.
From SnakeEyes.Examples.WideText Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Into.
  Context `{!refinedcG Σ}.

  (* A caller with enough room does not need either error reporter.
     Keep the complete physical row for a later operation. *)
  Theorem wp_client_ucs4_into e links client api file bad core h p cv fv cap flag path width s old :
    val_to_Z cv i64 = Some cap -> val_to_Z fv i32 = Some flag ->
    character_count (required (bool_decide (flag ≠ 0)) s) ≤ cap ->
    fntbl_entry client (impl_client_ucs4 api) -∗
    fntbl_entry api (impl_PyUnicode_AsUCS4 file bad core) -∗ fntbl_entry core (ucs_body e) -∗
    ucs_row e links h path width s -∗ target UCS4 p cap (Some old) [] -∗
    WP transfer client h p cv fv {{ v,
      ⌜v = val_of_loc p⌝ ∗ ucs_row e links h path width s ∗
      target UCS4 p cap (Some old) (required (bool_decide (flag ≠ 0)) s) }}.
  Proof.
    iIntros (Hcv Hfv Hfits) "Hclient Hapi Hcore Hrow Htarget".
    iAssert (⌜p ≠ NULL_loc⌝ ∗ loc_in_bounds p 0)%I as "#Hp".
    { iDestruct "Htarget" as "[(%Hnz & _) Hbytes]".
      iSplit; first by iPureIntro; intros ->. by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct "Hp" as "[%Hnz #Hb]".
    iApply (wp_forward [("receiver", PtrOp); ("output", PtrOp); ("size", IntOp ssize_t);
      ("copy_null", IntOp i32)] client api [val_of_loc h; val_of_loc p; cv; fv]
      with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_PyUnicode_AsUCS4 _ _ _ _ _ _ _ _ _ _ _ Hcv Hfv with "Hapi []");
      first by iApply wp_if_precond_alloc.
    have Hcap : 0 ≤ cap by unfold character_count in Hfits; lia.
    rewrite /transfer_call /transfer_bad bool_decide_false; last done.
    rewrite bool_decide_false; last lia.
    iApply (wp_as_ucs4_into _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcv Hfv with "Hcore Hrow Htarget").
    apply Z.ltb_ge in Hfits. rewrite /ucs_buffer_result Hfits. by iIntros "$ $".
  Qed.
End Into.
