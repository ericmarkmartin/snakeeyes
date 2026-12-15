From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ByteEscape.
From SnakeEyes.Iris Require Import Contract ByteEscape.
From SnakeEyes.CAPI Require Import Indexed Forward Stack CString Reference ByteEscape.
From SnakeEyes.Examples.ByteEscape Require Import Code.
Require SnakeEyes.CAPI.CharMap.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : escape_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.

  Lemma wp_decode client api :
    fntbl_entry client (impl_client_decode api) -∗
    escape_spec model runtime owned_ref api -∗ escape_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (u n r Hu). iIntros "!>" ([[p size] [q frac]] arg w) "Ha Hw".
    iDestruct "Ha" as "((%Hsize & Hb) & Hq)". simpl in Hsize.
    iPoseProof ("Hapi" $! u n r with "[]") as "#Hentry"; first done.
    iPoseProof ("Hentry" $! ((p,size),(q,frac)) arg w with "[Hb Hq] Hw") as "Hcall";
      first by iFrame.
    iApply (wp_forward [("input", PtrOp); ("size", IntOp ssize_t); ("errors", PtrOp);
      ("unicode", IntOp ssize_t); ("recode", PtrOp)] client api
      [val_of_loc p; size; val_of_loc q; u; val_of_loc r] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_strict client api p size input data alert w :
    unescape Strict input = Parsed data alert ->
    fntbl_entry client (impl_client_strict api) -∗ escape_spec model runtime owned_ref api -∗
    CharMap.byte_input (p,size) input -∗ runtime w None -∗
    WP call_index client p size {{ v, CharMap.byte_input (p,size) input ∗
      object_post runtime owned_ref (yields model data) v }}.
  Proof.
    iIntros (Hparse) "Hfn Hapi Hp Hw". iDestruct "Hp" as "[%Hsize Hb]". simpl in Hsize.
    iPoseProof (wp_parsed model runtime owned_ref api p size input data alert w Hparse
      with "Hapi [Hb] Hw") as "Hcall"; first by iFrame.
    iApply (wp_indexed ssize_t _ _ _ (character_count input) with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb". rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha");
      [by right | apply val_to_of_loc | exact Ha | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply (wp_int_local _ _ _ _ _ Hb Hsize with "Hb"). iIntros "Hb".
    iApply @wp_value. iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost". iApply wps_return.
    iFrame "Hpost". iSplitL "Ha".
    - iApply (forget_pointer _ _ Ha with "Ha").
    - iApply (forget_int _ _ _ _ Hb Hsize with "Hb").
  Qed.
End Clients.
