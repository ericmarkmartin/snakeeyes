From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed StructSequence.
From SnakeEyes.Iris Require Import Contract StructSequence.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Forward Stack Ssize Reference StructSequence.
From SnakeEyes.Examples.StructSequence Require Import Code.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : row_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable access : bool -> loc -> O -> description -> list (option O) -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Lemma wp_type client api unnamed permanent :
    fntbl_entry client (impl_client_type api) -∗
    type_api m runtime owned unnamed permanent api -∗ type_api m runtime owned unnamed permanent client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p d w Hd) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_new client api :
    fntbl_entry client (impl_client_new api) -∗
    new_api m runtime receiver access api -∗ new_api m runtime receiver access client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls d w Hcls) "Hp Hw".
    iApply (wp_forward_ptr with "Hfn"). iApply ("Hapi" with "[//] Hp Hw").
  Qed.

  Lemma wp_get client api :
    fntbl_entry client (impl_client_get api) -∗
    get_api runtime access live address api -∗ get_api runtime access live address client.
  Proof.
    iIntros "#Hfn #Hapi !>" (private p i x d slots n item w err Hi Hitem) "Hp Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hi with "Hfn").
    iApply ("Hapi" $! private p i x d slots n item w err with "[//] [//] Hp Hw").
  Qed.

  Lemma wp_fill client api :
    fntbl_entry client (impl_client_fill api) -∗
    fill_api m runtime owned access api -∗ fill_api m runtime owned access client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p i q x d slots n item w err Hi Hhole) "Hx Hy Hw".
    iPoseProof ("Hapi" $! p i q x d slots n item w err with "[//] [//] Hx Hy Hw") as "Hcall".
    unfold index_value in Hi.
    iApply (wp_forward_void [("receiver",PtrOp); ("key",IntOp ssize_t); ("value",PtrOp)]
      client api [val_of_loc p; i; val_of_loc q] with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_field_ref client get retain private p i x d slots n item w err :
    index_value i n -> at_index slots n = Some item ->
    fntbl_entry client (impl_client_field_ref get retain) -∗
    get_api runtime access live address get -∗ xnewref_spec runtime owned live address retain -∗
    access private p x d slots -∗ runtime w err -∗
    WP call_index client p i {{ v, access private p x d slots ∗
      optional_ref owned item v ∗ runtime w err }}.
  Proof.
    iIntros (Hi Hitem) "Hfn #Hget #Hretain Hp Hw".
    iApply (wp_indexed ssize_t _ _ _ n with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof ("Hget" $! private p i x d slots n item w err with "[//] [//] Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hborrow & Hp & Hw)".
    iApply (wp_wand with "(Hretain [//] Hw)"). iIntros (r) "(_ & Href & Hw)".
    iApply wps_return. iFrame "Hp Href Hw".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
  Qed.

  Lemma wp_install client get put p i q x d slots n item w err :
    index_value i n -> at_index slots n = Some None ->
    fntbl_entry client (impl_client_install get put) -∗
    fill_api m runtime owned access put -∗ get_api runtime access live address get -∗
    access true p x d slots -∗ owned q item -∗ runtime w err -∗
    WP call_three client p i q {{ v, ∃ updated after,
       ⌜write_field m x slots n item w updated after ∧ borrowed live address after (Some item) v⌝ ∗
       access true p x d updated ∗ runtime after err }}.
  Proof.
    iIntros (Hi Hhole) "Hfn Hput Hget Hx Hy Hw".
    iPoseProof (fill_get m runtime owned index_value (borrowed live address) access
      (fill_binding put) (get_binding get) p i q x d slots n item w err Hi Hhole
      with "Hput Hget Hx Hy Hw") as "Hcall".
    iApply (wp_three _ (IntOp ssize_t) with "Hfn"); first exact (val_to_Z_length _ _ _ Hi).
    iIntros (a b c blocks Ha Hb Hc) "Ha Hb Hc".
    rewrite /three_env /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "Hcall"). iIntros (u) "H".
    iDestruct "H" as (updated after Hwrite) "Hread".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hread"). iIntros (v) "(%Hborrow & Hx & Hw)".
    iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    iSplitL "Hb"; first by iApply (forget_int _ _ _ _ Hb Hi with "Hb").
    iSplitL "Hc"; first by iApply (forget_pointer with "Hc").
    iExists updated, after. by iFrame.
  Qed.
End Clients.
