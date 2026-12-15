From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Embedding MainProgram.
From SnakeEyes.Iris Require Import Contract Embedding MainProgram.
From SnakeEyes.CAPI Require Import Forward Binding MainProgram.
From SnakeEyes.Examples.MainProgram Require Import Code.
Local Open Scope string_scope.

Definition body which := match which with
  | WideInput => impl_client_wide
  | BytesInput => impl_client_bytes
  end.

Section Clients.
  Context `{!refinedcG Σ} {W T I F : Type}.
  Variable m : launcher W T I F.
  Variable ops : process_ops Σ W T I.
  Variable returning : argv_kind -> paths -> list text -> W -> iProp Σ.
  Local Notation program := (main_api m ops returning).

  Lemma wp_main which client api :
    fntbl_entry client (body which api) -∗ program which api -∗ program which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (n a words stale settings w Hcount) "Hargs Hstate Hsafe".
    iPoseProof ("Hapi" $! n a words stale settings w with "[//] Hargs Hstate Hsafe") as "H".
    destruct Hcount as [_ Hcount]. unfold argc in Hcount.
    have Hbody : body which api = impl_client_wide api by destruct which.
    iEval (rewrite Hbody) in "Hfn".
    iApply (wp_forward [("argc",IntOp i32);("argv",PtrOp)] client api [n;val_of_loc (base a)]
      with "Hfn H"); [check_forwarder|check_arguments].
  Qed.

  Theorem wp_usage_error client api a name stale settings w :
    let words := [name;ascii "-c"] in
    fntbl_entry client (impl_client_wide api) -∗ program WideInput api -∗
    inputs WideInput a words -∗ process (host m) ops (Dormant stale settings) w -∗
    returning WideInput settings words w -∗
    WP main_call client (i2v 2 i32,a) {{ v,
      ⌜val_to_Z v i32 = Some 2⌝ ∗ returned WideInput a words ∗
      ∃ after, process (host m) ops (Dormant false empty_paths) after }}.
  Proof.
    iIntros (words) "Hfn Hapi Hargs Hstate Hsafe".
    iPoseProof (wp_main WideInput client api with "Hfn Hapi") as "Hclient".
    by iApply (wp_missing_command m ops returning client a name stale settings w
      with "Hclient Hargs Hstate Hsafe").
  Qed.
End Clients.
