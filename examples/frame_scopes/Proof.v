From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Traceback FrameScopes.
From SnakeEyes.Iris Require Import Contract FrameScopes.
From SnakeEyes.CAPI Require Import Unary Nullary Stack Reference Binding Traceback FrameScopes.
From SnakeEyes.Examples.FrameScopes Require Import Code.

Definition namespace_client key mode :=
  match key, mode with
  | Builtins, Borrow => impl_client_builtins
  | Builtins, Strong => impl_client_frame_builtins
  | Globals, Borrow => impl_client_globals
  | Globals, Strong => impl_client_frame_globals
  end.

Definition locals_client mode :=
  match mode with Borrow => impl_client_locals | Strong => impl_client_frame_locals end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W A O E : Type}.
  Variable m : scopes W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable owned : loc -> O -> iProp Σ.

  Lemma wp_namespace client api key mode :
    fntbl_entry client (namespace_client key mode api) -∗
    namespace_api m runtime live address owned key mode api -∗
    namespace_api m runtime live address owned key mode client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w err) "Hw".
    have Hbody : namespace_client key mode api = impl_client_globals api by destruct key, mode; done.
    rewrite Hbody. iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_locals client api mode :
    fntbl_entry client (locals_client mode api) -∗
    locals_api m runtime live address owned mode api -∗
    locals_api m runtime live address owned mode client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw".
    have Hbody : locals_client mode api = impl_client_locals api by destruct mode; done.
    rewrite Hbody. iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_frame client api :
    fntbl_entry client (impl_client_frame api) -∗
    frame_api m runtime live address api -∗ frame_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  (* Promotion of a borrowed nullable result implements the strong
     globals contract, including with an exception already pending. *)
  Lemma wp_hold_globals client get promote :
    fntbl_entry client (impl_client_hold_globals get promote) -∗
    namespace_api m runtime live address owned Globals Borrow get -∗
    xnewref_spec runtime owned live address promote -∗
    namespace_api m runtime live address owned Globals Strong client.
  Proof.
    iIntros "#Hfn #Hget #Hpromote !>" (w err) "Hw".
    iPoseProof (wp_retain m runtime live address owned Globals get promote w err
      with "Hget Hpromote Hw") as "H".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (v) "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "H". iApply wps_return. done.
  Qed.

  Variable receiver : loc -> O -> iProp Σ.
  Variable loaned : W -> option E -> iProp Σ.

  Lemma wp_current_code client get read w :
    fntbl_entry client (impl_client_current_code get read) -∗
    frame_api m runtime live address get -∗
    code_api (traces m) loaned receiver owned read -∗
    frame_access m runtime live address receiver loaned -∗ runtime w None -∗
    WP Call (Val client) [] {{ code_post m runtime owned w }}.
  Proof.
    iIntros "Hfn Hget Hread Haccess Hw".
    iPoseProof (wp_frame_code m runtime live address owned receiver loaned get read w
      with "Hget Hread Haccess Hw") as "Hcall".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (a rest ->) "[Ha Hrest]".
    iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->. simpl.
    iExists (λ v, (a ↦|void*| ∗ code_post m runtime owned w v)%I).
    iSplitL "Ha Hcall"; last first.
    { iIntros (v) "[Ha H]". by iFrame. }
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "[Htest H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st'; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Ha"). iIntros (Ha) "Ha".
    wps_bind. iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|exact Hwidth|].
    iNext. iIntros (st1) "Ha". rewrite Hcast.
    iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[-> Hnull]|[%Hnz Hread]]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. iApply wps_return. iFrame "Hnull". iExists v. by iFrame.
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|exact Hwidth|].
      iNext. iIntros (st2) "Ha". rewrite Hcast.
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
      iApply (wp_wand with "Hread"). iIntros (r) "H".
      iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.

  Corollary wp_known_code client get read w a f :
    current m w = Some a -> visible m w a = Some f ->
    fntbl_entry client (impl_client_current_code get read) -∗
    frame_api m runtime live address get -∗
    code_api (traces m) loaned receiver owned read -∗
    frame_access m runtime live address receiver loaned -∗ runtime w None -∗
    WP Call (Val client) [] {{ v,
      optional_ref owned (Some (code (info m w a))) v ∗ runtime w None }}.
  Proof.
    iIntros (Ha Hf) "Hfn Hget Hread Haccess Hw".
    iPoseProof (wp_current_code client get read w with "Hfn Hget Hread Haccess Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "Hpost".
    by iApply (code_already_visible m runtime pointer_value owned w a f v Ha Hf with "Hpost").
  Qed.
End Clients.
