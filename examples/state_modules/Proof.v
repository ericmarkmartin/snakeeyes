From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StateModules.
From SnakeEyes.CAPI Require Import Unary Binary Stack Reference StateModules.
From SnakeEyes.Examples.StateModules Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : registry W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_find client api :
    fntbl_entry client (impl_client_find api) -∗
    find_api m runtime live address api -∗ find_api m runtime live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w saved) "Hd Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hd Hw").
  Qed.

  Lemma wp_add client api :
    fntbl_entry client (impl_client_add api) -∗
    add_api m runtime receiver api -∗ add_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p d x w Hsafe) "Hp Hd Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p d x w with "[//] Hp Hd Hw").
  Qed.

  Lemma wp_remove client api :
    fntbl_entry client (impl_client_remove api) -∗
    remove_api m runtime api -∗ remove_api m runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w Hsafe) "Hd Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hd Hw").
  Qed.

  Lemma wp_retain client get promote d w saved :
    fntbl_entry client (impl_client_retain get promote) -∗
    find_api m runtime live address get -∗
    xnewref_spec runtime owned live address promote -∗
    fields m w d -∗ runtime w saved -∗
    WP call_ptr client d {{ held m runtime owned d w saved }}.
  Proof.
    iIntros "Hfn Hget Hpromote Hd Hw".
    iPoseProof (wp_retain_calls m runtime owned live address get promote d w saved
      with "Hget Hpromote Hd Hw") as "H".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H". by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
