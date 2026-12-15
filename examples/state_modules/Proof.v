From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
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

  Variable N : option namespace.

  Lemma wp_find client api :
    fntbl_entry client (impl_client_find api) -∗
    find_with m runtime live address N api -∗ find_with m runtime live address N client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w saved) "Hd Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hd Hw").
  Qed.

  Lemma wp_add client api :
    fntbl_entry client (impl_client_add api) -∗
    add_with m runtime receiver N api -∗ add_with m runtime receiver N client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p d x w Hsafe) "Hp Hd Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p d x w with "[//] Hp Hd Hw").
  Qed.

  Lemma wp_remove client api :
    fntbl_entry client (impl_client_remove api) -∗
    remove_with m runtime N api -∗ remove_with m runtime N client.
  Proof.
    iIntros "#Hfn #Hapi !>" (d w Hsafe) "Hd Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hd Hw").
  Qed.

  Lemma wp_retain client get promote d w saved :
    fntbl_entry client (impl_client_retain get promote) -∗
    find_with m runtime live address N get -∗
    xnewref_spec runtime owned live address promote -∗
    view m N w d -∗ runtime w saved -∗
    WP call_ptr client d {{ held_with m runtime owned N d w saved }}.
  Proof.
    iIntros "Hfn Hget Hpromote Hd Hw".
    iPoseProof (wp_retain_with m runtime owned live address N get promote d w saved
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
