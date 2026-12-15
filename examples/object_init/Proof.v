From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import Contract ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Forward Stack Output Ssize Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code.

Local Notation variable_layout := struct___cerbty_unnamed_tag_882.

Lemma header_layout (p : loc) :
  ly_size struct__object = 16%nat /\ ly_size variable_layout = 24%nat /\
  p at{struct__object}ₗ "ob_refcnt" = (p +ₗ 0) /\
  p at{struct__object}ₗ "ob_type" = (p +ₗ 8) /\
  p at{variable_layout}ₗ "ob_size" = (p +ₗ 16).
Proof. by repeat split. Qed.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_init client api :
    fntbl_entry client (impl_client_init api) -∗
    init_api m runtime receiver fresh token api -∗ init_api m runtime receiver fresh token client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v h i p cls w l n old Hv Hi Hok) "Hh Hp Hw".
    iPoseProof ("Hapi" $! v h i p cls w l n old with "[//] [//] [//] Hh Hp Hw") as "Hcall".
    iApply (wp_forward [("receiver", PtrOp); ("value", PtrOp)]
      client api [v; val_of_loc h] with "Hfn Hcall"); first check_forwarder.
    constructor; [exact (ptr_layout _ _ Hv)|check_arguments].
  Qed.

  Lemma wp_init_var client api :
    fntbl_entry client (impl_client_init_var api) -∗
    init_var_api m runtime receiver fresh token api -∗
    init_var_api m runtime receiver fresh token client.
  Proof.
    iIntros "#Hfn #Hapi !>" (v h i p cls w l n old Hv Hi Hok) "Hh Hp Hw".
    iPoseProof ("Hapi" $! v h i p cls w l n old with "[//] [//] [//] Hh Hp Hw") as "Hcall".
    destruct Hi as [k [Hi _]]. unfold index_value in Hi.
    iApply (wp_forward [("receiver", PtrOp); ("key", PtrOp); ("value", IntOp ssize_t)]
      client api [v; val_of_loc h; i] with "Hfn Hcall"); first check_forwarder.
    constructor; [exact (ptr_layout _ _ Hv)|check_arguments].
  Qed.

  Lemma wp_generic_alloc client api :
    fntbl_entry client (impl_client_generic_alloc api) -∗
    alloc_api m runtime receiver fresh api -∗ alloc_api m runtime receiver fresh client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h i cls w l n Hi Hok) "Hh Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hi with "Hfn").
    iApply ("Hapi" $! h i cls w l n with "[//] [//] Hh Hw").
  Qed.

  Lemma wp_generic_new client api :
    fntbl_entry client (impl_client_generic_new api) -∗
    new_api m runtime receiver fresh owned api -∗ new_api m runtime receiver fresh owned client.
  Proof.
    iIntros "#Hfn #Hapi !>" (h args kw cls w l Hok) "Hh Hw".
    iApply (wp_forward_three _ _ PtrOp h (val_of_loc args) kw with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    iApply ("Hapi" $! h args kw cls w l with "[//] Hh Hw").
  Qed.

  Lemma wp_default_new client api h args kw cls w l :
    layout_at m w cls l ∧ generic_fits c_target l 0 -> default_allocator m w cls = true ->
    fntbl_entry client (impl_client_generic_new api) -∗
    new_api m runtime receiver fresh owned api -∗ receiver h cls -∗ runtime w None -∗
    WP call_three client h (val_of_loc args) kw
      {{ v, ∃ p, ⌜val_to_loc v = Some p⌝ ∗
          alloc_postcondition c_target m runtime receiver NULL_loc fresh zero_byte h cls w l 0 p }}.
  Proof.
    iIntros (Hok Hslot) "Hfn Hapi Hh Hw".
    iPoseProof (wp_generic_new with "Hfn Hapi") as "#Hnew".
    iPoseProof ("Hnew" $! h args kw cls w l with "[//] Hh Hw") as "Hcall".
    iEval (rewrite /new_post Hslot) in "Hcall". done.
  Qed.

  Lemma wp_allocate_fixed client api malloc h cls w :
    layout_at m w cls empty_layout -> raw_ok m w cls ->
    fntbl_entry client (impl_client_allocate_fixed api malloc) -∗
    malloc_api token ObjectDomain malloc -∗ init_api m runtime receiver fresh token api -∗
    receiver h cls -∗ runtime w None -∗
    WP call_ptr client h {{ empty_result m runtime receiver fresh h cls w }}.
  Proof.
    iIntros (Hl Hraw) "Hfn #Hmalloc Hinit Hh Hw".
    iApply (wp_pointer_blocks "receiver" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof ("Hmalloc" $! (i2v 16 size_t) 16 with "[]") as "Halloc"; first done.
    iApply (wp_wand with "Halloc"). iIntros (v) "H".
    iDestruct "H" as (p Hv) "Hblock".
    iApply (wp_deref with "Ha"); [by right|apply val_to_of_loc|exact Ha|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ha". rewrite mem_cast_id_loc.
    iPoseProof (wp_init_malloc m runtime receiver fresh token api h cls w v p
      Hv Hl Hraw with "Hinit Hh Hw Hblock") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "Hr". iApply wps_return. iFrame "Hr". by iApply (forget_pointer with "Ha").
  Qed.
End Clients.
