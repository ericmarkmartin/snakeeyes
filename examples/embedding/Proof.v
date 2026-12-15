From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Embedding.
From SnakeEyes.Iris Require Import Contract Embedding.
From SnakeEyes.CAPI Require Import Nullary Forward Binding Embedding.
From SnakeEyes.Examples.Embedding Require Import Code.
Local Open Scope string_scope.

Section Embedding.
  Context `{!refinedcG Σ} {W T I F : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.
  Local Notation start := (initialize_api m ops).
  Local Notation explicit := (initialize_ex_api m ops).
  Local Notation finish := (finalize_api m ops).

  Lemma wp_initialize client api :
    fntbl_entry client (impl_client_initialize api) -∗ start api -∗ start client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a signals s w Hdecode) "Hstate Hsafe".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" $! a signals s w with "[//] Hstate Hsafe").
  Qed.

  Lemma wp_initialize_ex client api :
    fntbl_entry client (impl_client_initialize_ex api) -∗ explicit api -∗ explicit client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a signals s w Hdecode) "Hstate Hsafe".
    unfold signal_mode in Hdecode.
    iApply (wp_forward_void [("signals",IntOp i32)] client api [a] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" $! a signals s w with "[//] Hstate Hsafe").
  Qed.

  Lemma wp_finalize client api :
    fntbl_entry client (impl_client_finalize api) -∗ finish false api -∗ finish false client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s w) "Hstate".
    rewrite /finish_entry /caesium_binding /=.
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hstate").
  Qed.

  Lemma wp_finalize_ex client api :
    fntbl_entry client (impl_client_finalize_ex api) -∗ finish true api -∗ finish true client.
  Proof.
    iIntros "#Hfn #Hapi !>" (s w) "Hstate".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hstate").
  Qed.

  Theorem wp_cycle client first again last stale settings w :
    fntbl_entry client (impl_client_cycle last again first) -∗
    explicit first -∗ start again -∗ finish true last -∗
    process m ops (Dormant stale settings) w -∗ safe_start ops false settings w -∗
    WP Call (Val client) [] {{ cycle_result m ops settings w }}.
  Proof.
    iIntros "Hfn Hfirst Hagain Hlast Hstate Hsafe".
    iPoseProof (wp_cycle_calls m ops first again last stale settings w
      with "Hfirst Hagain Hlast Hstate Hsafe") as "H".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    do 2 (iApply (wp_wand with "H"); iIntros (?) "H"; iApply wps_exprs;
      iApply step_fupd_intro => //; iModIntro; wps_bind).
    iApply (wp_wand with "H"). iIntros (out) "H". iApply wps_return. done.
  Qed.

  Theorem wp_repeated client first second s w :
    fntbl_entry client (impl_client_repeated first second) -∗
    finish false first -∗ finish true second -∗ process m ops s w -∗
    WP Call (Val client) [] {{ repeated_result m ops s w }}.
  Proof.
    iIntros "Hfn Hfirst Hsecond Hstate".
    iPoseProof (wp_repeated_calls m ops first second s w
      with "Hfirst Hsecond Hstate") as "H".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "H"). iIntros (?) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "H"). iIntros (out) "H". iApply wps_return. done.
  Qed.
End Embedding.

Section Queries.
  Context `{!refinedcG Σ} {X : Type}.
  Variable position : X -> point.
  Variable view : X -> iProp Σ.
  Local Notation observe := (query_api position view).

  Lemma wp_initialized client api :
    fntbl_entry client (impl_client_initialized api) -∗
    observe IsInitialized api -∗ observe IsInitialized client.
  Proof.
    iIntros "#Hfn #Hapi !>" (x) "Hview".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hview").
  Qed.

  Lemma wp_finalizing client api :
    fntbl_entry client (impl_client_finalizing api) -∗
    observe IsFinalizing api -∗ observe IsFinalizing client.
  Proof.
    iIntros "#Hfn #Hapi !>" (x) "Hview".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hview").
  Qed.

  Theorem wp_probe client initialized finalizing x :
    fntbl_entry client (impl_client_probe finalizing initialized) -∗
    observe IsInitialized initialized -∗ observe IsFinalizing finalizing -∗ view x -∗
    WP Call (Val client) [] {{ probe_result position view x }}.
  Proof.
    iIntros "Hfn Hi Hf Hview".
    iPoseProof (wp_probe_calls position view initialized finalizing x
      with "Hi Hf Hview") as "H".
    iApply (wp_nullary_blocks with "Hfn"); [done|done|].
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply (wp_wand with "H"). iIntros (v) "[%Hv H]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct (position x) eqn:Hpoint; simpl.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; rewrite /subst_stmt /subst_l /subst /=]).
      wps_bind. iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. done.
    - iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. iApply wps_return. rewrite /probe_result Hpoint. by iFrame.
    - do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; rewrite /subst_stmt /subst_l /subst /=]).
      wps_bind. iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. done.
  Qed.
End Queries.

Section Lifecycle.
  Context `{!refinedcG Σ} {W T I F : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.
  Local Notation observation_of := (λ x : mode T I * W, Runtime.Embedding.observation x.1).
  Local Notation resources := (λ x : mode T I * W, process m ops x.1 x.2).
  Local Notation query := (query_api observation_of resources).

  (* Even after a flush error, the caller can observe shutdown and
     recover the host resources for reconfiguration and restart. *)
  Theorem wp_cycle_then_probe client probe first again last init closing stale settings w :
    fntbl_entry client (impl_client_cycle last again first) -∗
    fntbl_entry probe (impl_client_probe closing init) -∗
    initialize_ex_api m ops first -∗ initialize_api m ops again -∗ finalize_api m ops true last -∗
    query IsInitialized init -∗ query IsFinalizing closing -∗
    process m ops (Dormant stale settings) w -∗ safe_start ops false settings w -∗
    WP Call (Val client) [] {{ v, WP Call (Val probe) [] {{ r,
      ⌜val_to_Z r i32 = Some 1⌝ ∗ cycle_result m ops settings w v }} }}.
  Proof.
    iIntros "Hfn Hprobe Hfirst Hagain Hlast Hi Hf Hstate Hsafe".
    iPoseProof (wp_cycle m ops client first again last stale settings w
      with "Hfn Hfirst Hagain Hlast Hstate Hsafe") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (failed Hv after Hcycle) "Hstate".
    iPoseProof (wp_probe observation_of resources probe init closing
      (Dormant true (path_state m after), after) with "Hprobe Hi Hf Hstate") as "H".
    iApply (wp_wand with "H"). iIntros (r) "[$ Hstate]".
    iExists failed. iSplit; first done. iExists after. by iFrame.
  Qed.
End Lifecycle.
