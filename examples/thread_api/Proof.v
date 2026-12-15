From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI.
From SnakeEyes.Iris Require Import Contract ThreadAPI.
From SnakeEyes.CAPI Require Import Binding Unary Nullary Forward Stack ThreadAPI.
From SnakeEyes.Examples.ThreadAPI Require Import Code.

Section Clients.
  Context {W I : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> iProp Σ.
  Variable saved : T -> I -> iProp Σ.
  Variable handles : state_handles T I.
  Local Notation address := (thread_address handles).

  Lemma wp_init_threads client api :
    fntbl_entry client (impl_client_init_threads api) -∗
    init_threads_api runtime api -∗ init_threads_api runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw".
    iApply (wp_forward_void [] client api [] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_save client api :
    fntbl_entry client (impl_client_save api) -∗
    save_api model worker runtime saved handles api -∗
    save_api model worker runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcurrent) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_restore client api :
    fntbl_entry client (impl_client_restore api) -∗
    attach_api model worker runtime saved handles api -∗
    attach_api model worker runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc (address t)] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! t i w with "[//] Ht Hw").
  Qed.

  Lemma wp_acquire client api :
    fntbl_entry client (impl_client_acquire api) -∗
    attach_api model worker runtime saved handles api -∗
    attach_api model worker runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hv) "Ht Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc (address t)] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! t i w with "[//] Ht Hw").
  Qed.

  Lemma wp_release client api :
    fntbl_entry client (impl_client_release api) -∗
    release_thread_api model worker runtime saved handles api -∗
    release_thread_api model worker runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hv) "Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc (address t)] with "Hfn");
      [check_forwarder|check_arguments|]. iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_thread client api :
    fntbl_entry client (impl_client_thread api) -∗
    thread_api model worker runtime handles api -∗
    thread_api model worker runtime handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcurrent) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_interpreter client api :
    fntbl_entry client (impl_client_interpreter api) -∗
    interpreter_api model worker runtime handles api -∗
    interpreter_api model worker runtime handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (t i w Hcurrent) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_swap client api :
    fntbl_entry client (impl_client_swap api) -∗
    swap_api model worker runtime saved handles api -∗
    swap_api model worker runtime saved handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (old next w Hcan) "Ht Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! old next w with "[//] Ht Hw").
  Qed.

  Lemma wp_owner client api :
    fntbl_entry client (impl_client_owner api) -∗
    thread_owner_api model worker runtime handles api -∗
    thread_owner_api model worker runtime handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current t i w Hcurrent Husable) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! current t i w with "[//] [//] Hw").
  Qed.

  Lemma wp_thread_id client api :
    fntbl_entry client (impl_client_thread_id api) -∗
    thread_id_api model worker runtime handles api -∗
    thread_id_api model worker runtime handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current t i w Hcurrent Husable) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! current t i w with "[//] [//] Hw").
  Qed.

  Lemma wp_interpreter_id client api :
    fntbl_entry client (impl_client_interpreter_id api) -∗
    interpreter_id_api model worker runtime handles api -∗
    interpreter_id_api model worker runtime handles client.
  Proof.
    iIntros "#Hfn #Hapi !>" (current t i w Hcurrent Husable) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" $! current t i w with "[//] [//] Hw").
  Qed.

  Theorem wp_allow client restore save get t i w :
    attached_thread model worker t i w ->
    fntbl_entry client (impl_client_allow restore save get) -∗
    save_api model worker runtime saved handles save -∗
    attach_api model worker runtime saved handles restore -∗
    thread_api model worker runtime handles get -∗ runtime w -∗
    WP Call (Val client) [] {{ v, ⌜thread_result handles (Some t) v⌝ ∗
      round_post model worker runtime t i w }}.
  Proof.
    iIntros (Hcurrent) "Hfn Hsave Hrestore Hget Hw".
    iPoseProof (allow_calls model worker runtime saved handles save restore get t i w Hcurrent
      with "Hsave Hrestore Hget Hw") as "Hcall".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (a rest ->) "[Ha Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (a ↦|void*| ∗ ⌜thread_result handles (Some t) v⌝ ∗
      round_post model worker runtime t i w)%I).
    iSplitL "Ha Hcall"; last (iIntros (v) "[Ha H]"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (p) "[%Hp Hrestore]".
    have -> := thread_result_eq handles t p Hp.
    iApply (wps_store _ _ _ PtrOp _ _ (val_of_loc_n_length _ _) with "Ha").
    iIntros (Ha) "Ha". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hrestore"). iIntros (u) "Hget".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_wand with "Hget"). iIntros (v) "H".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_current_id client get read t i w :
    attached_thread model worker t i w ->
    fntbl_entry client (impl_client_current_id get read) -∗
    thread_api model worker runtime handles get -∗
    thread_id_api model worker runtime handles read -∗ runtime w -∗
    WP Call (Val client) [] {{ v, ⌜val_to_Z v u64 = Some (state_number model t)⌝ ∗ runtime w }}.
  Proof.
    iIntros (Hcurrent) "Hfn Hget Hread Hw".
    iPoseProof (current_id_calls model worker runtime handles get read t i w Hcurrent
      with "Hget Hread Hw") as "Hcall".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->. simpl.
    iExists (λ v, (⌜val_to_Z v u64 = Some (state_number model t)⌝ ∗ runtime w)%I).
    iSplitL "Hcall"; last (iIntros (v) "H"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "Hcall"). iIntros (p) "[%Hp Hread]".
    have -> := thread_result_eq handles t p Hp.
    iApply (wp_wand with "Hread"). iIntros (v) "H". iApply wps_return. done.
  Qed.
End Clients.
