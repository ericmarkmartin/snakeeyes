From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import SourceLine SyntaxLocation.
From SnakeEyes.CAPI Require Import Unary Forward Stack CString Exception SyntaxLocation.
From SnakeEyes.Examples.SyntaxLocation Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable src : source_model W O E.
  Variable model : location_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Lemma wp_text client api :
    fntbl_entry client (impl_client_text api) -∗
    program_api src runtime owned api -∗ program_api src runtime owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v raw line w Hv) "Hp Hw".
    iPoseProof ("Hapi" $! p v raw line w with "[//] Hp Hw") as "Hcall".
    unfold integer in Hv.
    iApply (wp_forward [("filename", PtrOp); ("line", IntOp i32)] client api
      [val_of_loc p.1; v] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Corollary wp_no_text client api p v raw line w :
    integer v line -> raw = None \/ line <= 0 ->
    fntbl_entry client (impl_client_text api) -∗
    program_api src runtime owned api -∗ optional_cstring_fraction p raw -∗ runtime w None -∗
    WP line_call client (p,v) {{ z, optional_cstring_fraction p raw ∗
      ⌜val_to_loc z = Some NULL_loc⌝ ∗ ∃ after,
        ⌜program_text src raw line w None None after⌝ ∗ runtime after None }}.
  Proof.
    iIntros (Hv Habsent) "Hfn Hapi Hp Hw".
    iPoseProof (wp_text with "Hfn Hapi") as "H".
    by iApply (wp_no_line _ _ _ _ _ _ _ _ _ Hv Habsent with "H Hp Hw").
  Qed.

  Lemma wp_location client api :
    fntbl_entry client (impl_client_location api) -∗
    location_api model runtime api -∗ location_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v raw line w e Hpre) "Hp Hw".
    iPoseProof ("Hapi" $! p v raw line w e with "[//] Hp Hw") as "Hcall".
    destruct Hpre as [Hv _]. unfold integer in Hv.
    iApply (wp_forward_void [("filename", PtrOp); ("line", IntOp i32)] client api
      [val_of_loc p.1; v] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_column client api :
    fntbl_entry client (impl_client_column api) -∗
    column_api model runtime api -∗ column_api model runtime client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p v z raw line col w e Hpre) "Hp Hw".
    iPoseProof ("Hapi" $! p v z raw line col w e with "[//] Hp Hw") as "Hcall".
    destruct Hpre as [Hv [Hz _]]. unfold integer in Hv, Hz.
    iApply (wp_forward_void [("filename", PtrOp); ("line", IntOp i32); ("column", IntOp i32)]
      client api [val_of_loc p.1; v; z] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_capture client api take p raw w e :
    usable model raw w e ->
    fntbl_entry client (impl_client_capture take api) -∗
    location_api model runtime api -∗ get_raised_spec runtime exception_ref take -∗
    optional_cstring_fraction p raw -∗ runtime w (Some e) -∗
    WP call_ptr client p.1 {{ result model runtime exception_ref p raw w e }}.
  Proof.
    iIntros (Hsafe) "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_capture_start model runtime exception_ref api take p raw w e Hsafe
      with "Hapi Htake Hp Hw") as "Hstart".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc. iApply @wp_value.
    iApply (wp_wand with "Hstart"). iIntros (ignored) "Htake".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (z) "Hpost".
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.

  Corollary wp_capture_no_filename client api take w e :
    fntbl_entry client (impl_client_capture take api) -∗
    location_api model runtime api -∗ get_raised_spec runtime exception_ref take -∗
    runtime w (Some e) -∗
    WP call_ptr client NULL_loc {{ v, exception_reference exception_ref (Some e) v ∗
      ∃ after, ⌜annotate model e None 1 (-1) w after⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hfn Hapi Htake Hw".
    iPoseProof (wp_capture client api take (NULL_loc,1%Qp) None w e I
      with "Hfn Hapi Htake [] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "[_ $]".
  Qed.
End Clients.
