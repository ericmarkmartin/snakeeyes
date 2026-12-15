From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import ThreadIdentity ExceptionStack GILState.
From SnakeEyes.Iris Require Import Contract GILScopes GILState.
From SnakeEyes.CAPI Require Import Binding Unary Nullary Forward Stack GILState.
From SnakeEyes.Examples.GILState Require Import Code.

Section Clients.
  Context {W I : Type} `{Countable Native, Countable T, Countable D,
    !refinedcG Σ, !ghost_mapG Σ nat (handler_stack (worker_id Native * gil_mode T))}.
  Variable model : gil_model W Native T I D.
  Variable worker : worker_id Native.
  Variable κ : gname.
  Variable runtime : auto_context T -> W -> iProp Σ.
  Variable address : W -> T -> loc.

  Lemma wp_ensure client api :
    fntbl_entry client (impl_client_ensure api) -∗
    ensure_api model worker κ runtime api -∗ ensure_api model worker κ runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (ctx w Hv) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hs").
  Qed.

  Lemma wp_release client api :
    fntbl_entry client (impl_client_release api) -∗
    release_api model worker κ runtime api -∗ release_api model worker κ runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v ctx t w Hv Hvalid) "Ht Hs".
    iApply (wp_forward_void [("state", IntOp u32)] client api [v] with "Hfn").
    - check_forwarder.
    - constructor; [by eapply integer_arg|constructor].
    - iApply ("Hapi" with "[//] [//] Ht Hs").
  Qed.

  Lemma wp_this_state client api :
    fntbl_entry client (impl_client_this_state api) -∗
    this_state_api model worker κ runtime address api -∗
    this_state_api model worker κ runtime address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (ctx w Hv) "Hs".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hs").
  Qed.

  Theorem wp_balanced client ensure release ctx w :
    auto_valid model worker ctx w ->
    fntbl_entry client (impl_client_balanced ensure release) -∗
    ensure_api model worker κ runtime ensure -∗ release_api model worker κ runtime release -∗
    auto_state worker κ runtime ctx w -∗
    WP Call (Val client) [] {{ balanced_post model worker κ runtime gil_token ctx w (lock_on_entry ctx) }}.
  Proof.
    iIntros (Hvalid) "Hfn #Hensure #Hrelease Hs".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (a rest ->) "[Ha Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (a ↦|it_layout u32| ∗
      balanced_post model worker κ runtime gil_token ctx w (lock_on_entry ctx) v)%I).
    iSplitL "Ha Hs"; last (iIntros (v) "[Ha H]"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "(Hensure [//] Hs)"). iIntros (v) "Hpost".
    iAssert ⌜gil_token v (lock_on_entry ctx)⌝%I as %Hv.
    { iDestruct "Hpost" as "[$ _]". }
    iApply (wps_store _ _ _ (IntOp u32) _ _ (val_to_Z_length _ _ _ Hv) with "Ha").
    iIntros (Ha) "Ha". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iPoseProof (close_ensured model worker κ runtime gil_token
      (projected_binding (λ u : val, Call (Val release) [Val u]) (λ _, tt)) ctx w v
      with "Hrelease Hpost") as "H".
    iApply (wp_wand with "H"). iIntros (r) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wps_return. iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha".
    by iFrame.
  Qed.

  Theorem wp_nested client ensure release ctx w :
    auto_valid model worker ctx w ->
    fntbl_entry client (impl_client_nested ensure release) -∗
    ensure_api model worker κ runtime ensure -∗ release_api model worker κ runtime release -∗
    auto_state worker κ runtime ctx w -∗
    WP Call (Val client) [] {{ balanced_post model worker κ runtime gil_token ctx w AlreadyHeld }}.
  Proof.
    iIntros (Hvalid) "Hfn #Hensure #Hrelease Hs".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (a rest ->) "[Ha Hrest]".
    iDestruct (big_sepL2_cons_inv_r with "Hrest") as (b tail ->) "[Hb Htail]".
    iDestruct (big_sepL2_nil_inv_r with "Htail") as %->. simpl.
    iExists (λ v, (a ↦|it_layout u32| ∗ b ↦|it_layout u32| ∗
      balanced_post model worker κ runtime gil_token ctx w AlreadyHeld v)%I).
    iSplitL "Ha Hb Hs"; last (iIntros (v) "(Ha & Hb & H)"; by iFrame).
    iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "(Hensure [//] Hs)"). iIntros (outer) "(%Ho & Hticket & H)".
    iDestruct "H" as (t during Hfirst) "Hs". have Hready := proj2 (proj2 Hfirst).
    iApply (wps_store _ _ _ (IntOp u32) _ _ (val_to_Z_length _ _ _ Ho) with "Hb").
    iIntros (Hb) "Hb". wps_bind.
    iApply (wp_wand with "(Hensure [//] Hs)"). iIntros (inner) "Hpost".
    iAssert ⌜gil_token inner AlreadyHeld⌝%I as %Hi.
    { iDestruct "Hpost" as "[$ _]". }
    iApply (wps_store _ _ _ (IntOp u32) _ _ (val_to_Z_length _ _ _ Hi) with "Ha").
    iIntros (Ha) "Ha". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha".
    iPoseProof (close_inner model worker κ runtime gil_token
      (projected_binding (λ u : val, Call (Val release) [Val u]) (λ _, tt)) ctx t during inner
      with "Hrelease Hpost") as "H".
    iApply (wp_wand with "H"). iIntros (r) "[_ Hs]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_int_local _ _ _ _ _ Hb Ho with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hrelease [//] [//] Hticket Hs)").
    iIntros (u) "H". iDestruct "H" as (after Hlast) "Hs".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hi with "Ha"). iIntros "Ha".
    iApply wps_return. iPoseProof (forget_int _ _ _ _ Ha Hi with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Ho with "Hb") as "Hb".
    iFrame "Ha Hb". iSplit; first done. iExists after. iFrame. iPureIntro. by exists t, during.
  Qed.
End Clients.
