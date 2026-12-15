From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception Errors State.
From SnakeEyes.CAPI Require Import Unary Nullary Forward Reference State.
From SnakeEyes.Examples.State Require Import Code.

Definition fields := [("type", PtrOp); ("value", PtrOp); ("trace", PtrOp)].
Definition fetch_client src :=
  match src with Pending => impl_client_fetch | Handled => impl_client_get_info end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : state_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_get_handled client api :
    fntbl_entry client (impl_client_get_handled api) -∗ get_handled_spec model runtime owned_ref api -∗
    get_handled_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (w err) "Hw".
    iApply (wp_forward_nullary with "Hfn"). iApply ("Hapi" with "Hw").
  Qed.

  Lemma wp_set_handled client api :
    fntbl_entry client (impl_client_set_handled api) -∗ set_handled_spec model runtime receiver api -∗
    set_handled_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p obj next w err Hnext) "Hp Hw".
    iApply (wp_forward_void [("receiver", PtrOp)] client api [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Lemma wp_fetch src client api :
    fntbl_entry client (fetch_client src api) -∗ fetch_spec model runtime owned_ref src api -∗
    fetch_spec model runtime owned_ref src client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r w err) "Hp Hq Hr Hw".
    have Hbody : fetch_client src api = void_forwarder fields api by destruct src; done.
    rewrite Hbody. iApply (wp_forward_void fields client api
      [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn"); [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hp Hq Hr Hw").
  Qed.

  Lemma wp_restore client api :
    fntbl_entry client (impl_client_restore api) -∗ restore_spec model runtime owned_ref api -∗
    restore_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a b c w old saved) "Hparts Hw".
    iApply (wp_forward_void fields client api [val_of_loc a; val_of_loc b; val_of_loc c] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "Hparts Hw").
  Qed.

  Lemma wp_set_info client api :
    fntbl_entry client (impl_client_set_info api) -∗ set_info_spec model runtime owned_ref api -∗
    set_info_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (a b c parts next w err Hnext) "Hparts Hw".
    iApply (wp_forward_void fields client api [val_of_loc a; val_of_loc b; val_of_loc c] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hparts Hw"). done.
  Qed.

  Lemma wp_normalize client api :
    fntbl_entry client (impl_client_normalize api) -∗ normalize_spec model runtime owned_ref api -∗
    normalize_spec model runtime owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r parts w Hvalid) "Hparts Hw".
    iApply (wp_forward_void fields client api [val_of_loc p; val_of_loc q; val_of_loc r] with "Hfn");
      [check_forwarder|check_arguments|].
    iApply ("Hapi" with "[] Hparts Hw"). done.
  Qed.

  (* Check the generated stack layout, all three stores, and all three
     loads. Fetch clears the indicator, so Restore has no old error to drop. *)
  Lemma wp_roundtrip client fetch restore w err :
    fntbl_entry client (impl_client_roundtrip fetch restore) -∗
    fetch_spec model runtime owned_ref Pending fetch -∗ restore_spec model runtime owned_ref restore -∗
    runtime w err -∗ WP Call (Val client) [] {{ _, runtime w err }}.
  Proof.
    iIntros "Hfn #Hfetch #Hrestore Hw".
    iApply (wp_call (val_of_loc client) [] with "Hfn"); [apply val_to_of_loc|constructor|].
    iNext. iIntros (args locals _) "Hargs Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hargs") as %->.
    iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (p ls ->) "[Hp Hls]".
    iDestruct (big_sepL2_cons_inv_r with "Hls") as (r ls' ->) "[Hr Hls]".
    iDestruct (big_sepL2_cons_inv_r with "Hls") as (q ls'' ->) "[Hq Hls]".
    iDestruct (big_sepL2_nil_inv_r with "Hls") as %->. simpl.
    iDestruct (heap_mapsto_layout_has_layout with "Hp") as %Hp.
    iDestruct (heap_mapsto_layout_has_layout with "Hq") as %Hq.
    iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
    iExists (λ _, (p ↦|void*| ∗ r ↦|void*| ∗ q ↦|void*| ∗ runtime w err)%I).
    iSplitL "Hp Hq Hr Hw"; last first.
    { iIntros (v) "(Hp & Hr & Hq & Hw)". by iFrame. }
    iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_wand with "(Hfetch Hp Hq Hr Hw)"). iIntros (v) "[Hslots Hw]".
    iDestruct "Hslots" as (a b c) "(Hp & Hq & Hr & Hrefs)".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hp");
      [by right | apply val_to_of_loc | exact Hp | apply val_of_loc_n_length |].
    iNext. iIntros (st) "Hp". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hq");
      [by right | apply val_to_of_loc | exact Hq | apply val_of_loc_n_length |].
    iNext. iIntros (st') "Hq". rewrite mem_cast_id_loc.
    iApply (wp_deref with "Hr");
      [by right | apply val_to_of_loc | exact Hr | apply val_of_loc_n_length |].
    iNext. iIntros (st'') "Hr". rewrite mem_cast_id_loc.
    iPoseProof ("Hrestore" $! a b c w None err with "Hrefs Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (result) "H".
    iDestruct "H" as (after Hafter) "Hw". simpl in Hafter. subst after.
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
    iSplitL "Hp". { iExists (val_of_loc a). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hr". { iExists (val_of_loc c). iFrame. eauto using val_of_loc_n_length. }
    iSplitL "Hq". { iExists (val_of_loc b). iFrame. eauto using val_of_loc_n_length. }
    done.
  Qed.
End Clients.
