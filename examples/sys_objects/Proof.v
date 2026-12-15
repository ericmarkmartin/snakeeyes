From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import SysObjects.
From SnakeEyes.CAPI Require Import Unary Nullary Binary Stack Forward Reference AsciiConversion SysObjects.
From SnakeEyes.Examples.SysObjects Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : system W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    get_api m runtime live address api -∗ get_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p key w err) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_set client api :
    fntbl_entry client (impl_client_set api) -∗
    set_api m runtime receiver api -∗ set_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p h key value w) "Hp Hh Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hh Hw").
  Qed.

  Lemma wp_hold client get promote p key w err :
    fntbl_entry client (impl_client_hold get promote) -∗
    get_api m runtime live address get -∗ xnewref_spec runtime owned live address promote -∗
    name p key -∗ runtime w err -∗
    WP call_ptr client p.1 {{ held_post m runtime owned p key w err }}.
  Proof.
    iIntros "Hfn Hget Hpromote Hp Hw".
    iPoseProof (wp_retain m runtime owned live address get promote p key w err
      with "Hget Hpromote Hp Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer with "Ha"); first done. iIntros "Ha".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. by iFrame.
  Qed.

  Lemma wp_xoptions client api :
    fntbl_entry client (impl_client_xoptions api) -∗
    options_api m runtime live address api -∗ options_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w Hretained) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "[//] Hw").
  Qed.

  Lemma wp_hold_options client get promote w :
    retained m live w ->
    fntbl_entry client (impl_client_hold_options get promote) -∗
    options_api m runtime live address get -∗ xnewref_spec runtime owned live address promote -∗
    runtime w None -∗
    WP Call (Val client) [] {{ object_post runtime owned (options m w) }}.
  Proof.
    iIntros (Hlive) "Hfn Hget Hpromote Hw".
    iPoseProof (wp_retain_options m runtime owned live address get promote w Hlive
      with "Hget Hpromote Hw") as "H".
    iApply (wp_nullary with "Hfn"). iIntros (blocks).
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (r) "H". iApply wps_return. done.
  Qed.

  Lemma wp_reset client api :
    fntbl_entry client (impl_client_reset api) -∗
    reset_api m runtime api -∗ reset_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w) "Hw".
    iPoseProof ("Hapi" with "Hw") as "H".
    iApply (wp_forward_void [] client api [] with "Hfn H"); [check_forwarder|done].
  Qed.

  Lemma wp_preinit client api preinit :
    fntbl_entry client (impl_client_reset api) -∗
    preinit_api preinit api -∗ preinit_api preinit client.
  Proof.
    iIntros "#Hfn #Hapi !>" (queued) "Hstartup".
    iPoseProof ("Hapi" with "Hstartup") as "H".
    iApply (wp_forward_void [] client api [] with "Hfn H"); [check_forwarder|done].
  Qed.
End Clients.
