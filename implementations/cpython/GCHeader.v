From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import Fields SizeDispatch TypeChecks ReferenceCode Increment CountWord
  CFunctionWrite GCNewCode GCReference.

Local Open Scope string_scope.

Record header_env := HeaderEnv {
  set_type : loc;
  retain_type : loc;
  new_ref : loc;
  initial_ref : loc;
  runtime_global : loc;
}.

Definition initialize_body e := impl__PyObject_Init (retain_type e) (set_type e) (new_ref e).

Section Header.
  Context `{!refinedcG Σ}.

  Definition initialize_entries e api : iProp Σ :=
    (fntbl_entry api (initialize_body e) ∗
     fntbl_entry (set_type e) impl_Py_SET_TYPE ∗ fntbl_entry (retain_type e) impl_Py_INCREF ∗
     fntbl_entry (new_ref e) (impl__Py_NewReference (initial_ref e)) ∗
     fntbl_entry (initial_ref e) (impl_new_reference (runtime_global e)))%I.

  Definition type_space p : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗ (p +ₗ 8) ↦|void*|)%I.

  (* A new object retains write permission for the whole type word.
     Existing users can borrow it through the fractional view. *)
  Definition type_word p t : iProp Σ :=
    (loc_in_bounds p (ly_size struct__object) ∗
     ⌜has_layout_loc (p +ₗ 8) void*⌝ ∗ (p +ₗ 8) ↦ val_of_loc t)%I.

  Lemma type_word_borrow p t : type_word p t -∗ object_type p t.
  Proof.
    iIntros "(#Hb & %Halign & Hfield)". iFrame "Hb". iSplit; first done.
    by iExists 1%Qp.
  Qed.

  Lemma wp_Py_SET_TYPE_full api p t :
    fntbl_entry api impl_Py_SET_TYPE -∗ type_space p -∗
    WP call_pair api p t {{ _, type_word p t }}.
  Proof.
    iIntros "Hapi [#Hb Hfield]".
    iApply (wp_type_pair_named "ob" "type" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hbarg".
    iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_ptr_local _ _ _ Hb with "Hbarg"). iIntros "Hbarg".
    iApply (wps_method_store _ _ _ p struct__object "ob_type" (p +ₗ 8) t _ _ Ha
      with "Hb Ha Hfield"); [by eexists|done|done|]. iIntros "Ha [%Halign Hfield]".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hbarg") as "Hbarg".
    by iFrame "Ha Hbarg Hb Hfield".
  Qed.

  Lemma wp_Py_SET_TYPE api p t :
    fntbl_entry api impl_Py_SET_TYPE -∗ type_space p -∗
    WP call_pair api p t {{ _, object_type p t }}.
  Proof.
    iIntros "Hapi Htype". iPoseProof (wp_Py_SET_TYPE_full with "Hapi Htype") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hword". by iApply type_word_borrow.
  Qed.

  (* The pinned GIL build increments ob_type before setting the new
     count to one. This also covers a saturated type with no write. *)
  Theorem wp__PyObject_Init_full e api p t n :
    initialize_entries e api -∗ type_space p -∗ count_space p -∗ low_count t n -∗
    tracer_disabled (runtime_global e) -∗
    WP call_pair api p t {{ _, type_word p t ∗ low_count p 1 ∗ upper_half p ∗
      low_count t (incremented n) ∗ tracer_disabled (runtime_global e) }}.
  Proof.
    iIntros "(Hapi & Hset & Hinc & Hnew & Hinitial) Hspace Hcount Htype Htrace".
    iApply (wp_type_pair_named "op" "typeobj" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". iApply wps_goto; first by rewrite /local_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ p Ha) as "#Hobj". iPoseProof (read_cast with "Hobj") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (wp_Py_SET_TYPE_full _ p t with "Hset Hspace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hfield".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local _ t Hb) as "#Ht". iPoseProof (read_cast with "Ht") as "#Hcast2".
    iApply ("Hcast2" with "Hb"). iIntros "Hb".
    iPoseProof (wp_Py_INCREF with "Hinc Htype") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "Htype".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hobj" with "Ha"). iIntros "Ha".
    iPoseProof (wp__Py_NewReference with "Hnew Hinitial Hcount Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(Hlo & Hhi & Htrace)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb". by iFrame.
  Qed.

  Theorem wp__PyObject_Init e api p t n :
    initialize_entries e api -∗ type_space p -∗ count_space p -∗ low_count t n -∗
    tracer_disabled (runtime_global e) -∗
    WP call_pair api p t {{ _, object_type p t ∗ low_count p 1 ∗ upper_half p ∗
      low_count t (incremented n) ∗ tracer_disabled (runtime_global e) }}.
  Proof.
    iIntros "Hentries Htype Hcount Hclass Htrace".
    iPoseProof (wp__PyObject_Init_full with "Hentries Htype Hcount Hclass Htrace") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hword $]". by iApply type_word_borrow.
  Qed.
End Header.
