From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringFormat FormattedErrors.
From SnakeEyes.CAPI Require Import Binary Ternary Forward Stack Reference Exception
  AsciiConversion FormattedErrors.
From SnakeEyes.Examples.FormattedErrors Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable owned_error : loc -> E -> iProp Σ.
  Variable m : error_format W O E.

  Lemma wp_format client api :
    fntbl_entry client (impl_client_format api) -∗
    error_api m runtime receiver api -∗ error_api m runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p q args cls fmt pat value saved w Hfmt) "Hinput Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! h p q args cls fmt pat value saved w with "[//] Hinput Hw").
  Qed.

  Lemma wp_format_v project client api :
    fntbl_entry client (impl_client_format_v api) -∗
    list_api m runtime receiver project api -∗ list_api m runtime receiver project client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h p q args cls fmt pat value saved w Hfmt) "Hinput Hw".
    iApply (wp_forward_three _ _ PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! h p q args cls fmt pat value saved w with "[//] Hinput Hw").
  Qed.

  Lemma wp_capture client api take h p q cls fmt pat value saved w :
    parse fmt = Some pat ->
    fntbl_entry client (impl_client_capture take api) -∗
    error_api m runtime receiver api -∗ get_raised_spec runtime owned_error take -∗
    present receiver h cls -∗ name p fmt -∗ name q value -∗ runtime w saved -∗
    WP call_three client h (val_of_loc p.1) q.1
      {{ capture m runtime receiver owned_error h p q cls fmt pat value saved w }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Htake Hh Hp Hq Hw".
    iPoseProof (wp_capture_calls m runtime receiver owned_error api take h p q cls
      fmt pat value saved w Hfmt with "Hapi Htake Hh Hp Hq Hw") as "H".
    iApply (wp_three _ PtrOp with "Hfn"); first apply val_of_loc_n_length.
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "H"). iIntros (v) "[_ H]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_pointer with "Hb").
    by iApply (forget_pointer with "Hc").
  Qed.

  Variable wm : warning_format W O E.

  Lemma wp_warn client api :
    fntbl_entry client (impl_client_warn api) -∗
    warning_api wm runtime receiver WarnFormat api -∗ warning_api wm runtime receiver WarnFormat client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h v p q obj level fmt pat value w (Hv & Hlevel & Hok & Hfmt))
      "Hh Hp Hq Hw".
    iPoseProof ("Hapi" $! h v p q obj level fmt pat value w
      with "[] Hh Hp Hq Hw") as "H"; first done.
    iApply (wp_forward [("category", PtrOp); ("level", IntOp ssize_t);
      ("format", PtrOp); ("value", PtrOp)] client api
      [val_of_loc h; v; val_of_loc p.1; val_of_loc q.1] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_resource client api :
    fntbl_entry client (impl_client_resource api) -∗
    warning_api wm runtime receiver Resource api -∗ warning_api wm runtime receiver Resource client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h v p q obj level fmt pat value w (Hv & Hlevel & Hok & Hfmt))
      "Hh Hp Hq Hw".
    iPoseProof ("Hapi" $! h v p q obj level fmt pat value w
      with "[] Hh Hp Hq Hw") as "H"; first done.
    iApply (wp_forward [("source", PtrOp); ("level", IntOp ssize_t);
      ("format", PtrOp); ("value", PtrOp)] client api
      [val_of_loc h; v; val_of_loc p.1; val_of_loc q.1] with "Hfn H");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_warning_error client api take p q fmt pat value w :
    parse fmt = Some pat ->
    fntbl_entry client (impl_client_warning_error take api) -∗
    warning_api wm runtime receiver WarnFormat api -∗ get_raised_spec runtime owned_error take -∗
    name p fmt -∗ name q value -∗ runtime w None -∗
    WP call_pair client p.1 q.1 {{ warning_result wm runtime owned_error p q fmt pat value w }}.
  Proof.
    iIntros (Hfmt) "Hfn Hapi Htake Hp Hq Hw".
    iPoseProof (wp_warning_calls wm runtime receiver owned_error api take p q fmt
      pat value w Hfmt with "Hapi Htake Hp Hq Hw") as "H".
    iApply (wp_pair with "Hfn"). iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply @wp_value. iApply (wp_cast_int _ _ (i2v 1 ssize_t) 1); [done|done|]. iNext.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "H"). iIntros (z) "H".
    iApply wps_return. iFrame "H".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.
End Clients.
