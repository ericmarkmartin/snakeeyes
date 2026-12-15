From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI AsyncExc.
From SnakeEyes.Iris Require Import Contract AsyncExc.
From SnakeEyes.CAPI Require Import Binding Reference Unary Forward Stack AsyncExc.
From SnakeEyes.Examples.AsyncExc Require Import Code.

Section Clients.
  Context {W I O E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : async_model W T I O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗ set_async_api model worker ops runtime receiver api -∗
    set_async_api model worker ops runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k p t i key next err w Hkey Hcan) "Hp Hw".
    iPoseProof ("Hapi" $! k p t i key next err w with "[//] [//] Hp Hw") as "Hcall".
    iApply (wp_forward [("target", IntOp u64); ("error", PtrOp)] client api [k; val_of_loc p]
      with "Hfn Hcall"); first check_forwarder.
    constructor; first by eapply integer_arg. check_arguments.
  Qed.

  Lemma wp_cancel client api :
    fntbl_entry client (impl_client_cancel api) -∗ set_async_api model worker ops runtime receiver api -∗
    cancel_api model worker ops runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (k t i key err w Hkey Hcan) "Hw".
    iPoseProof (wp_cancel_call model worker ops runtime receiver api k t i key err w Hkey Hcan
      with "Hapi Hw") as "Hcall".
    iApply (wp_scalar u64 _ _ _ key with "Hfn"); first done.
    iIntros (a blocks Ha) "Ha". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Ha Hkey with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "H". iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Ha Hkey with "Ha") as "Ha". by iFrame.
  Qed.

  Theorem wp_replace_and_cancel client api k p t i key next err w :
    async_key k key -> may_request model worker ops t i key w ->
    (∀ hit mid, request model worker ops t i key next err w hit mid -> protected ops i key mid) ->
    fntbl_entry client (impl_client_replace_and_cancel api) -∗
    set_async_api model worker ops runtime receiver api -∗
    live_argument receiver p next -∗ runtime w err -∗
    WP async_call client k p {{ cancelled model worker ops runtime receiver p t i key next err w }}.
  Proof.
    iIntros (Hkey Hcan Hsafe) "Hfn Hapi Hp Hw".
    iPoseProof (wp_two_calls model worker ops runtime receiver api k p t i key next err w Hkey Hcan Hsafe
      with "Hapi Hp Hw") as "Hcalls".
    iApply (wp_call (val_of_loc client) [k; val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first exact (val_to_Z_length _ _ _ Hkey).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst. inversion Htail; subst.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iExists (λ v, (a ↦|it_layout u64| ∗ b ↦|void*| ∗
        cancelled model worker ops runtime receiver p t i key next err w v)%I).
      iSplitL "Ha Hb Hcalls"; last (iIntros (v) "(Ha & Hb & H)"; by iFrame).
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hkey with "Ha"). iIntros "Ha".
      iApply (wp_deref with "Hb"); [by right|apply val_to_of_loc|exact Hb|apply val_of_loc_n_length|].
      iNext. iIntros (st) "Hb". rewrite mem_cast_id_loc.
      iApply (wp_wand with "Hcalls"). iIntros (r) "Hcancel".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Ha Hkey with "Ha"). iIntros "Ha". iApply @wp_value.
      iApply (wp_wand with "Hcancel"). iIntros (v) "H". iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Ha Hkey with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.
End Clients.
