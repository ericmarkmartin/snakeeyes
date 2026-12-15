From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI NativeThreads.
From SnakeEyes.Iris Require Import Contract NativeThreads.
From SnakeEyes.CAPI Require Import Unary Nullary Stack Forward Binding Memory NativeThreads.
From SnakeEyes.Examples.NativeThreads Require Import Code.

Section Clients.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : native_threads W Native I.
  Variable state : W -> iProp Σ.

  Lemma wp_init client api :
    fntbl_entry client (impl_client_init api) -∗
    init_api model worker ops state api -∗ init_api model worker ops state client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hworker) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_ident client api :
    fntbl_entry client (impl_client_ident api) -∗
    id_api model worker ops state ThreadIdent api -∗ id_api model worker ops state ThreadIdent client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hworker) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_native_id client api :
    fntbl_entry client (impl_client_native_id api) -∗
    id_api model worker ops state KernelID api -∗ id_api model worker ops state KernelID client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hworker) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_stacksize client api :
    fntbl_entry client (impl_client_stacksize api) -∗
    stack_api model worker ops state api -∗ stack_api model worker ops state client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcurrent) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_set_stacksize client api :
    fntbl_entry client (impl_client_set_stacksize api) -∗
    set_stack_api model worker ops state api -∗ set_stack_api model worker ops state client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v size t i w Hv Hcurrent) "Hw".
    iApply (wp_forward_scalar size_t _ _ _ size with "Hfn"); first done.
    iApply ("Hapi" $! v size t i w with "[//] [//] Hw").
  Qed.

  Theorem wp_configure client get set v size t i w :
    size_arg v size -> attached_thread model worker t i w ->
    fntbl_entry client (impl_client_configure get set) -∗ set_stack_api model worker ops state set -∗
    stack_api model worker ops state get -∗ state w -∗
    WP Call (Val client) [Val v] {{ configured model worker ops state size_arg t i w size }}.
  Proof.
    iIntros (Hv Hcurrent) "Hfn Hset Hget Hw".
    iPoseProof (wp_configuration model worker ops state set get v size t i w Hv Hcurrent
      with "Hset Hget Hw") as "Hcall".
    iApply (wp_scalar size_t _ _ _ size with "Hfn"); first done.
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hget".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "Hget"). iIntros (z) "H". iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_initialized_ident client get init :
    fntbl_entry client (impl_client_initialized_ident get init) -∗
    init_api model worker ops state init -∗ id_api model worker ops state ThreadIdent get -∗
    id_api model worker ops state ThreadIdent client.
  Proof.
    iIntros "#Hfn #Hinit #Hget !>" (w Hworker) "Hw".
    iPoseProof (wp_init_ident model worker ops state init get w Hworker
      with "Hinit Hget Hw") as "Hcall".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hread".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "Hread"). iIntros (z) "H". iApply wps_return. done.
  Qed.

  Context {O E : Type}.
  Variable info : info_model W I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Lemma wp_info client api :
    fntbl_entry client (impl_client_info api) -∗ thread_info_api model worker info runtime owned api -∗
    thread_info_api model worker info runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcurrent Hinit) "Hw".
    iApply (wp_forward_nullary with "Hfn").
    iApply ("Hapi" $! t i w with "[//] [//] Hw").
  Qed.
End Clients.
