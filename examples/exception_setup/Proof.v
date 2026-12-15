From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionSetup.
From SnakeEyes.CAPI Require Import Unary Reference Exception Stack Forward ExceptionSetup.
From SnakeEyes.Examples.ExceptionSetup Require Import Code.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : setup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable exception_ref : loc -> E -> iProp Σ.

  Lemma wp_create client api :
    fntbl_entry client (impl_client_create api) -∗
    create_api model runtime receiver owned_ref api -∗
    create_api model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[p base] dict] x w Hdict) "Hp Hw".
    iPoseProof ("Hapi" $! (p,base,dict) x w with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_forward [("name", PtrOp); ("base", PtrOp); ("dict", PtrOp)] client api
      [val_of_loc p.1; val_of_loc base; val_of_loc dict] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Corollary wp_default client api p full w :
    fntbl_entry client (impl_client_create api) -∗
    create_api model runtime receiver owned_ref api -∗
    octets p full -∗ runtime w None -∗
    WP Call (Val client) [Val p.1; Val NULL_loc; Val NULL_loc] {{ v,
      octets p full ∗ created model runtime owned_ref full w v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw".
    iPoseProof (wp_create with "Hfn Hapi") as "H".
    iApply (wp_create_default with "H Hp Hw").
  Qed.

  Lemma wp_document client api :
    fntbl_entry client (impl_client_document api) -∗
    document_api model runtime receiver owned_ref api -∗
    document_api model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[[p doc] base] dict] x w Hdict) "Hp Hw".
    iPoseProof ("Hapi" $! (p,doc,base,dict) x w with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_forward [("name", PtrOp); ("doc", PtrOp); ("base", PtrOp); ("dict", PtrOp)]
      client api [val_of_loc p.1; val_of_loc doc.1; val_of_loc base; val_of_loc dict]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_import client api :
    fntbl_entry client (impl_client_import api) -∗
    import_api model runtime receiver api -∗ import_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[msg name] path] x w) "Hp Hw".
    iPoseProof ("Hapi" $! (msg,name,path) x w with "Hp Hw") as "Hcall".
    iApply (wp_forward [("msg", PtrOp); ("name", PtrOp); ("path", PtrOp)] client api
      [val_of_loc msg; val_of_loc name; val_of_loc path] with "Hfn Hcall");
      [check_forwarder|check_arguments].
  Qed.

  Lemma wp_subclass client api :
    fntbl_entry client (impl_client_subclass api) -∗
    subclass_api model runtime receiver api -∗ subclass_api model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" ([[[cls msg] name] path] x w) "Hp Hw".
    iPoseProof ("Hapi" $! (cls,msg,name,path) x w with "Hp Hw") as "Hcall".
    iApply (wp_forward [("cls", PtrOp); ("msg", PtrOp); ("name", PtrOp); ("path", PtrOp)]
      client api [val_of_loc cls; val_of_loc msg; val_of_loc name; val_of_loc path]
      with "Hfn Hcall"); [check_forwarder|check_arguments].
  Qed.

  Lemma wp_capture client api take p msg w :
    fntbl_entry client (impl_client_capture take api) -∗
    import_api model runtime receiver api -∗ get_raised_spec runtime exception_ref take -∗
    live_argument receiver p msg -∗ runtime w None -∗
    WP call_ptr client p {{ captured model runtime receiver exception_ref p msg w }}.
  Proof.
    iIntros "Hfn Hapi Htake Hp Hw".
    iPoseProof (wp_start_capture model runtime receiver exception_ref api take p msg w
      with "Hapi Htake Hp Hw") as "Hstart".
    iApply (wp_pointer_blocks "receiver" _ _ _ _ with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto. { rewrite /pointer_blocks lookup_fmap. done. }
    iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iApply @wp_value. iApply @wp_value.
    iApply (wp_wand with "Hstart"). iIntros (v) "[_ Htake]".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_wand with "Htake"). iIntros (z) "Hpost".
    iApply wps_return. iFrame "Hpost". by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
