From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Signals.
From SnakeEyes.CAPI Require Import Forward Nullary Signals.
From SnakeEyes.Examples.Signals Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : signal_model W O E.
  Variable runtime : signal_state W -> option E -> iProp Σ.

  Lemma wp_interrupt client api :
    fntbl_entry client (impl_client_interrupt api) -∗
    interrupt_api model runtime api -∗ interrupt_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hs".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|done|].
    iApply ("Hapi" with "Hs").
  Qed.

  Lemma wp_request client api :
    fntbl_entry client (impl_client_request api) -∗
    request_api model runtime api -∗ request_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n s err Hv) "Hs".
    iPoseProof ("Hapi" $! v n s err with "[//] Hs") as "Hcall".
    unfold signum in Hv.
    iApply (wp_forward [("signum", IntOp i32)] client api [v]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Corollary wp_rejected client api v n s err :
    signum v n -> valid model n = false ->
    fntbl_entry client (impl_client_request api) -∗
    request_api model runtime api -∗ runtime s err -∗
    WP Call (Val client) [Val v] {{ z, ⌜val_to_Z z i32 = Some (-1)⌝ ∗ runtime s err }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hapi Hs".
    iPoseProof (wp_request with "Hfn Hapi") as "H".
    by iApply (wp_invalid _ _ _ _ _ _ _ Hv Hn with "H Hs").
  Qed.

  Lemma wp_occurred client api :
    fntbl_entry client (impl_client_occurred api) -∗
    occurred_api model runtime api -∗ occurred_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s err) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hs").
  Qed.

  Lemma wp_check client api :
    fntbl_entry client (impl_client_check api) -∗
    check_api model runtime api -∗ check_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hs").
  Qed.

  Local Lemma wp_then client (first second : loc) (Φ : val -> iProp Σ) :
    fntbl_entry client (nullary_function
      (expr: Call (Val first) [] ; Return (Call (Val second) []))%E) -∗
    WP Call (Val first) [] {{ _, WP Call (Val second) [] {{ Φ }} }} -∗
    WP Call (Val client) [] {{ Φ }}.
  Proof.
    iIntros "Hfn Hcall". iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (ignored) "Hsecond".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Hsecond"). iIntros (v) "Hpost".
    iApply wps_return. done.
  Qed.

  Lemma wp_consume client send take s err :
    eligible model (payload s) = true ->
    enabled (handler model (payload s) (sigint model)) = true ->
    fntbl_entry client (impl_client_consume send take) -∗
    interrupt_api model runtime send -∗ occurred_api model runtime take -∗
    runtime s err -∗ WP Call (Val client) [] {{ consumption model runtime s err }}.
  Proof.
    iIntros (Heligible Hon) "Hfn Hsend Htake Hs".
    iApply (wp_then with "Hfn").
    by iApply (wp_consume_start _ _ _ _ _ _ Heligible Hon with "Hsend Htake Hs").
  Qed.

  Lemma wp_deliver client send poll s :
    fntbl_entry client (impl_client_deliver poll send) -∗
    interrupt_api model runtime send -∗ check_api model runtime poll -∗
    runtime s None -∗ WP Call (Val client) [] {{ delivery model runtime s }}.
  Proof.
    iIntros "Hfn Hsend Hpoll Hs". iApply (wp_then with "Hfn").
    iApply (wp_delivery_start with "Hsend Hpoll Hs").
  Qed.
End Clients.
