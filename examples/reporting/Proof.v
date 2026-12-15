From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Reporting.
From SnakeEyes.Iris Require Import Reporting.
From SnakeEyes.CAPI Require Import Unary Forward Reference Exception Reporting.
From SnakeEyes.Examples.Reporting Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : report_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Lemma wp_display client api :
    fntbl_entry client (impl_client_display api) -∗
    display_api model runtime receiver api -∗ display_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (unused p q e tb w He) "Hp Hq Hw".
    iPoseProof ("Hapi" $! unused p q e tb w with "[//] Hp Hq Hw") as "Hcall".
    iApply (wp_forward_void [("unused", PtrOp); ("value", PtrOp); ("trace", PtrOp)]
      client api [val_of_loc unused; val_of_loc p; val_of_loc q] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_exception client api :
    fntbl_entry client (impl_client_exception api) -∗
    exception_api model runtime receiver api -∗ exception_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p e w He) "Hp Hw".
    iPoseProof ("Hapi" $! p e w with "[//] Hp Hw") as "Hcall".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_unraisable client api :
    fntbl_entry client (impl_client_unraisable api) -∗
    unraisable_api model runtime receiver api -∗ unraisable_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p obj w e) "Hp Hw".
    iPoseProof ("Hapi" $! p obj w e with "Hp Hw") as "Hcall".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_print client api :
    fntbl_entry client (impl_client_print api) -∗
    print_api model runtime api -∗ print_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w e Hsafe) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|done|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_print_ex client api :
    fntbl_entry client (impl_client_print_ex api) -∗
    print_ex_api model runtime api -∗ print_ex_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n w e Hpre) "Hw".
    iPoseProof ("Hapi" $! v n w e with "[//] Hw") as "Hcall".
    destruct Hpre as [Hv _]. unfold int_arg in Hv.
    iApply (wp_forward_void [("value", IntOp i32)] client api [v] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Corollary wp_returning client api v n w e :
    int_arg v n -> exits model w e = false ->
    (forall secondary, ~ hook_exit model (snapshot model w e) secondary) ->
    fntbl_entry client (impl_client_print_ex api) -∗
    print_ex_api model runtime api -∗ runtime w (Some e) -∗
    WP Call (Val client) [Val v] {{ _, printed model runtime (last_vars n) w e }}.
  Proof.
    iIntros (Hv Hexit Hhook) "Hfn Hapi Hw".
    iPoseProof (wp_print_ex with "Hfn Hapi") as "H".
    iApply (wp_print_ex_returning _ _ _ _ _ _ _ Hv Hexit Hhook with "H Hw").
  Qed.

  Lemma wp_confirm client api take p obj w e :
    fntbl_entry client (impl_client_confirm take api) -∗
    unraisable_api model runtime receiver api -∗ get_raised_spec runtime exception_ref take -∗
    live_argument receiver p obj -∗ runtime w (Some e) -∗
    WP call_ptr client p {{ confirmed model runtime receiver p obj w e }}.
  Proof.
    iIntros "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_confirm_start model runtime receiver exception_ref api take p obj w e
      with "Hapi Htake Hp Hw") as "Hcall".
    iApply (wp_after_unary with "Hfn Hcall"). by iIntros (v) "H".
  Qed.
End Clients.
