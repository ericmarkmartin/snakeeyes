From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Embedding Termination.
From SnakeEyes.Iris Require Import Contract Embedding Termination.
From SnakeEyes.CAPI Require Import Unary Forward Termination.
From SnakeEyes.Examples.Termination Require Import Code.
Local Open Scope string_scope.

Section Termination.
  Context `{!refinedcG Σ} {W T I F : Type}.
  Variable permit : terminal -> iProp Σ.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.
  Variable emergency : text -> iProp Σ.
  Local Notation orderly := (exit_api permit m ops).
  Local Notation fatal := (fatal_api permit emergency).

  Lemma impl_exit client api :
    fntbl_entry client (impl_client_exit api) -∗ orderly api -∗ orderly client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v n s w Hn) "Hstate Hhost".
    unfold integer in Hn.
    iApply (wp_forward_void [("status",IntOp i32)] client api [v] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" $! v n s w with "[//] Hstate Hhost").
  Qed.

  Lemma impl_fatal client api :
    fntbl_entry client (impl_client_fatal api) -∗ fatal api -∗ fatal client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p msg) "Hmsg Hsafe Hhost".
    iApply (wp_forward_void [("message",PtrOp)] client api [val_of_loc p.1] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hmsg Hsafe Hhost").
  Qed.

  Theorem wp_inactive client api v n stale settings w :
    integer v n ->
    fntbl_entry client (impl_client_exit api) -∗ orderly api -∗
    process m ops (Dormant stale settings) w -∗ permit (RequestExit n) -∗
    WP exit_call client v {{ _, False }}.
  Proof.
    iIntros (Hn) "Hfn Hapi Hstate Hpermit".
    iPoseProof (impl_exit with "Hfn Hapi") as "H".
    by iApply (wp_dormant_exit _ _ _ _ _ _ _ _ _ Hn with "H Hstate Hpermit").
  Qed.

  Theorem wp_running client api v n t i w :
    integer v n ->
    fntbl_entry client (impl_client_exit api) -∗ orderly api -∗
    process m ops (Online t i) w -∗ (permit (RequestExit n) ∧ permit (RequestExit 120)) -∗
    WP exit_call client v {{ _, False }}.
  Proof.
    iIntros (Hn) "Hfn Hapi Hstate Hpermit".
    iPoseProof (impl_exit with "Hfn Hapi") as "H".
    by iApply (wp_exit _ _ _ _ _ _ _ _ Hn with "H Hstate Hpermit").
  Qed.

  Theorem wp_abort client api p msg :
    fntbl_entry client (impl_client_fatal api) -∗ fatal api -∗
    message p msg -∗ emergency msg -∗ permit (RequestAbort msg) -∗
    WP fatal_call client p {{ _, False }}.
  Proof.
    iIntros "Hfn Hapi Hmsg Hsafe Hpermit".
    iPoseProof (impl_fatal with "Hfn Hapi") as "H".
    by iApply (wp_fatal with "H Hmsg Hsafe Hpermit").
  Qed.
End Termination.
