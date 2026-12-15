From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Codecs StringFormat FormattedObjects.
From SnakeEyes.CAPI Require Import Binary Stack Reference Exception AsciiConversion FormattedObjects.
From SnakeEyes.Examples.FormattedObjects Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Local Lemma wp_direct which client api :
    fntbl_entry client (binary_forwarder api) -∗
    format_api m runtime owned which api -∗ format_api m runtime owned which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q args fmt pat value w Hfmt) "Hp Hq Hargs Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p q args fmt pat value w with "[//] Hp Hq Hargs Hw").
  Qed.

  Local Lemma wp_list project which client api :
    fntbl_entry client (binary_forwarder api) -∗
    list_api m runtime owned project which api -∗ list_api m runtime owned project which client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q args fmt pat value w Hfmt) "Hp Hq Hargs Hw".
    iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" $! p q args fmt pat value w with "[//] Hp Hq Hargs Hw").
  Qed.

  Lemma wp_unicode client api :
    fntbl_entry client (impl_client_unicode api) -∗
    format_api m runtime owned Unicode api -∗ format_api m runtime owned Unicode client.
  Proof. apply wp_direct. Qed.

  Lemma wp_unicode_v project client api :
    fntbl_entry client (impl_client_unicode_v api) -∗
    list_api m runtime owned project Unicode api -∗ list_api m runtime owned project Unicode client.
  Proof. apply wp_list. Qed.

  Lemma wp_bytes client api :
    fntbl_entry client (impl_client_bytes api) -∗
    format_api m runtime owned ByteString api -∗ format_api m runtime owned ByteString client.
  Proof. apply wp_direct. Qed.

  Lemma wp_bytes_v project client api :
    fntbl_entry client (impl_client_bytes_v api) -∗
    list_api m runtime owned project ByteString api -∗ list_api m runtime owned project ByteString client.
  Proof. apply wp_list. Qed.

  Variable release : O -> option E -> W -> W -> Prop.
  Variable owned_error : loc -> E -> iProp Σ.

  Lemma wp_check client api drop take p q fmt pat value w :
    parse fmt = Some pat ->
    fntbl_entry client (impl_client_check take drop api) -∗
    format_api m runtime owned Unicode api -∗ decref_spec runtime owned release drop -∗
    get_raised_spec runtime owned_error take -∗
    name p fmt -∗ name q value -∗ runtime w None -∗
    WP call_pair client p.1 q.1 {{ check_post m runtime release owned_error p q fmt pat value w }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Hdrop Htake Hp Hq Hw".
    iPoseProof (wp_check_calls m runtime owned release owned_error api drop take
      p q fmt pat value w Hfmt with "Hapi Hdrop Htake Hp Hq Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (u) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
