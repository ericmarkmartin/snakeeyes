From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import AsciiConversion Errno.
From SnakeEyes.CAPI Require Import Unary Binary Forward Stack Exception AsciiConversion Errno.
From SnakeEyes.Examples.ErrnoErrors Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : errno_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable owned_exception : loc -> E -> iProp Σ.

  Lemma wp_plain client api :
    fntbl_entry client (impl_client_plain api) -∗
    plain_api model runtime errno receiver api -∗ plain_api model runtime errno receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_filename client api :
    fntbl_entry client (impl_client_filename api) -∗
    filename_api model runtime errno receiver api -∗ filename_api model runtime errno receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_path client api :
    fntbl_entry client (impl_client_path api) -∗
    path_api model runtime errno receiver api -∗ path_api model runtime errno receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw".
    iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_pair_client client api :
    fntbl_entry client (impl_client_pair api) -∗
    pair_api model runtime errno receiver api -∗ pair_api model runtime errno receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[cls first] second] x w) "Hp Hw".
    iPoseProof ("Hapi" $! (cls,first,second) x w with "Hp Hw") as "Hcall".
    iApply (wp_forward [("cls", PtrOp); ("first", PtrOp); ("second", PtrOp)] client api
      [val_of_loc cls; val_of_loc first; val_of_loc second] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_conversion_error client scan api take p input h cls old erange w :
    overflow (parse long_half SignedLong 10 input) = true ->
    fntbl_entry client (impl_client_conversion_error take api scan) -∗
    parse_api errno erange SignedLong scan -∗ plain_api model runtime errno receiver api -∗
    get_raised_spec runtime owned_exception take -∗
    name p input -∗ receiver h cls -∗ errno old -∗ runtime w None -∗
    WP call_pair client p.1 h {{ capture model runtime errno receiver owned_exception erange p input h cls w }}.
  Proof.
    iIntros (Hover) "Hfn Hscan Hapi Htake Hp Hh Herr Hw".
    iPoseProof (wp_conversion_start model runtime errno receiver owned_exception erange
      scan api take p input h cls old w Hover with "Hscan Hapi Htake Hp Hh Herr Hw") as "Hstart".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hstart"). iIntros (n) "Hreport".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hreport"). iIntros (v) "[_ Htake]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (z) "Hpost".
    iApply wps_return. iFrame "Hpost". iSplitL "Ha".
    - by iApply (forget_pointer with "Ha").
    - by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
