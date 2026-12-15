From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI ThreadData.
Require SnakeEyes.Runtime.FrameScopes.
From SnakeEyes.Iris Require Import Contract ThreadAPI ThreadData.
From SnakeEyes.CAPI Require Import Binding Unary Nullary Reference ThreadAPI ThreadData.
From SnakeEyes.Examples.ThreadData Require Import Code.

Section Clients.
  Context {W I A O E : Type} `{Countable Native, Countable T, Countable D, !refinedcG Σ}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable owned : loc -> O -> iProp Σ.
  Variable handles : state_handles T I.
  Variable dicts : state_dicts W T I O E.
  Variable frames : T -> FrameScopes.scopes W A O E.

  Lemma wp_thread_dict client api :
    fntbl_entry client (impl_client_thread_dict api) -∗
    thread_dict_api model worker runtime live address dicts api -∗
    thread_dict_api model worker runtime live address dicts client.
  Proof.
    iIntros "#Hfn [#Hget #Hdetached]". iSplit.
    - iIntros "!>" (t i w Hcurrent) "Hw".
      iApply (wp_forward_nullary with "Hfn"). iApply ("Hget" $! t i w with "[//] Hw").
    - iIntros "!>" (w Hdetached) "Hw".
      iApply (wp_forward_nullary with "Hfn"). iApply ("Hdetached" with "[//] Hw").
  Qed.

  Lemma wp_interpreter_dict client api :
    fntbl_entry client (impl_client_interpreter_dict api) -∗
    interpreter_dict_api model worker runtime live address handles dicts api -∗
    interpreter_dict_api model worker runtime live address handles dicts client.
  Proof.
    iIntros "#Hfn #Hget !>" (t i w Hcurrent) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hget" $! t i w with "[//] Hw").
  Qed.

  Lemma wp_frame client api :
    fntbl_entry client (impl_client_frame api) -∗
    thread_frame_api model worker runtime owned handles frames api -∗
    thread_frame_api model worker runtime owned handles frames client.
  Proof.
    iIntros "#Hfn #Hget !>" (current t i w Hcurrent Husable) "Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hget" $! current t i w with "[//] [//] Hw").
  Qed.

  Theorem wp_current_frame client get read t i w :
    attached_thread model worker t i w ->
    fntbl_entry client (impl_client_current_frame get read) -∗
    thread_api model worker (λ w, runtime w None) handles get -∗
    thread_frame_api model worker runtime owned handles frames read -∗ runtime w None -∗
    WP Call (Val client) [] {{ current_frame model worker runtime owned frames t i w }}.
  Proof.
    iIntros (Hcurrent) "Hfn Hget Hread Hw".
    iPoseProof (frame_calls model worker runtime owned handles frames get read t i w Hcurrent
      with "Hget Hread Hw") as "Hcall".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "Hcall"). iIntros (p) "[%Hp Hread]".
    have -> := thread_result_eq handles t p Hp.
    iApply (wp_wand with "Hread"). iIntros (v) "H". iApply wps_return. done.
  Qed.

  Theorem wp_keep_dict client get keep t i w :
    attached_thread model worker t i w ->
    fntbl_entry client (impl_client_keep_dict get keep) -∗
    thread_dict_api model worker runtime live address dicts get -∗
    xnewref_spec runtime owned live address keep -∗ runtime w None -∗
    WP Call (Val client) [] {{ kept_dict model worker runtime owned dicts t i w }}.
  Proof.
    iIntros (Hcurrent) "Hfn Hget Hkeep Hw".
    iPoseProof (keep_calls model worker runtime live address owned dicts get keep t i w Hcurrent
      with "Hget Hkeep Hw") as "Hcall".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "Hcall"). iIntros (p) "Hkeep".
    iApply (wp_wand with "Hkeep"). iIntros (v) "H". iApply wps_return. done.
  Qed.
End Clients.
