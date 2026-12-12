From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.CAPI Require Import Binary Lookup.
From SnakeEyes.Examples.Lookup Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : lookup_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable unicode : World -> Object -> Prop.

  Lemma wp_get_client kind client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (match kind with Attribute => impl_client_attr api
                                      | Item => impl_client_item api end) -∗
    get_spec model runtime receiver owned_ref unicode kind api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ get_post model runtime receiver owned_ref kind p q obj key w }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Definition presence_client kind policy :=
    match kind, policy with
    | Attribute, Propagate => impl_client_has_attr_checked
    | Attribute, ReportUnraisable => impl_client_has_attr
    | Item, Propagate => impl_client_has_item_checked
    | Item, ReportUnraisable => impl_client_has_item
    end.

  Lemma wp_presence_client kind policy client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (presence_client kind policy api) -∗
    presence_spec model runtime receiver unicode kind policy api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ presence_post model runtime receiver kind policy p q obj key w }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    destruct kind, policy; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "[] Hp Hq Hw"); done.
  Qed.

  Lemma wp_optional_client kind client api p q obj key w :
    valid_key unicode kind w key ->
    fntbl_entry client (match kind with Attribute => impl_client_optional_attr api
                                      | Item => impl_client_optional_item api end) -∗
    optional_spec model runtime receiver owned_ref unicode kind api -∗
    receiver p obj -∗ receiver q key -∗ runtime w None -∗
    WP call_pair client p q {{ v, ∃ out after,
      optional_post model runtime receiver owned_ref kind p q obj key w out after v }}.
  Proof.
    iIntros (Hkey) "Hfn #Hapi Hp Hq Hw".
    have Hbody : (match kind with Attribute => impl_client_optional_attr api
                                | Item => impl_client_optional_item api end) =
                 impl_client_optional_attr api by destruct kind; done.
    rewrite Hbody.
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length | constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (slot rest ->) "[Hslot Hrest]".
      iDestruct (big_sepL2_nil_inv_r with "Hrest") as %->.
      inversion Hlayout as [|first ? tail ? Hfirst Htail]; subst.
      inversion Htail as [|second ? extra ? Hsecond Hextra]; subst.
      inversion Hextra; subst. simpl.
      iDestruct "Hargs" as "(Hfirst & Hsecond & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hslot") as %Hslot.
      iExists (λ v, (first ↦|void*| ∗ second ↦|void*| ∗ slot ↦|void*| ∗
        ∃ out after, optional_post model runtime receiver owned_ref kind p q obj key w out after v)%I).
      iSplitL "Hfirst Hsecond Hslot Hp Hq Hw".
      + iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
        iNext. rewrite /subst_stmt /subst_l /subst /=.
        wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_deref with "Hfirst");
          [by right | apply val_to_of_loc | exact Hfirst | apply val_of_loc_n_length |].
        iNext. iIntros (st) "Hfirst". rewrite mem_cast_id_loc.
        iApply (wp_deref with "Hsecond");
          [by right | apply val_to_of_loc | exact Hsecond | apply val_of_loc_n_length |].
        iNext. iIntros (st') "Hsecond". rewrite mem_cast_id_loc.
        iApply @wp_value. simpl.
        iPoseProof ("Hapi" with "[] Hp Hq Hw Hslot") as "Hcall"; first done.
        iApply (wp_wand with "Hcall"). iIntros (status) "Hpost".
        iDestruct "Hpost" as (out after ptr Hstatus) "[Hslot Hresult]".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. wps_bind.
        iApply (wp_deref with "Hslot");
          [by right | apply val_to_of_loc | exact Hslot | apply val_of_loc_n_length |].
        iNext. iIntros (st'') "Hslot". rewrite mem_cast_id_loc.
        iApply wps_return. iSplitL "Hfirst".
        * iExists (val_of_loc p). iFrame. eauto using val_of_loc_n_length.
        * iSplitL "Hsecond".
          { iExists (val_of_loc q). iFrame. eauto using val_of_loc_n_length. }
          iSplitL "Hslot".
          { iExists (val_of_loc ptr). iFrame. eauto using val_of_loc_n_length. }
          iExists out, after. done.
      + iIntros (v) "(Hfirst & Hsecond & Hslot & Hv)". by iFrame.
  Qed.
End Clients.
