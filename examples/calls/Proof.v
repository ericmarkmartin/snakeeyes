From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Calls TypeChecks.
From SnakeEyes.Iris Require Import Temporary.
From SnakeEyes.CAPI Require Import Stack Branch Status TypeChecks.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Forward Calls Discard Exception Reference.
From SnakeEyes.Examples.Calls Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : call_model W O E.
  Variable comparisons : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Lemma wp_noargs client api :
    fntbl_entry client (impl_client_noargs api) -∗ noargs_spec model runtime receiver owned_ref api -∗
    noargs_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_args client api :
    fntbl_entry client (impl_client_args api) -∗ args_spec model runtime receiver owned_ref api -∗
    args_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x args w Hargs) "Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_kwargs client api :
    fntbl_entry client (impl_client_kwargs api) -∗ kwargs_spec model runtime receiver owned_ref api -∗
    kwargs_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q r x args kwargs w Ha Hk) "Hp Hq Hr Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn"); [apply val_of_loc_n_length | apply mem_cast_id_loc |].
    iApply ("Hapi" with "[] [] Hp Hq Hr Hw"); done.
  Qed.

  Lemma wp_type client api :
    fntbl_entry client (impl_client_type api) -∗ type_spec model runtime receiver owned_ref api -∗
    type_spec model runtime receiver owned_ref client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "Hp Hw").
  Qed.

  Lemma wp_test kind client api :
    fntbl_entry client (match kind with InstanceTest => impl_client_instance api
                                      | SubclassTest => impl_client_subclass api end) -∗
    test_spec model runtime receiver kind api -∗ test_spec model runtime receiver kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y w) "Hp Hq Hw".
    destruct kind; iApply (wp_forward_pair with "Hfn"); iApply ("Hapi" with "Hp Hq Hw").
  Qed.

  Lemma wp_subtype client api :
    fntbl_entry client (impl_client_subtype api) -∗
    subtype_spec model runtime receiver api -∗ subtype_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q x y w Hx Hy) "Hp Hq Hw". iApply (wp_forward_pair with "Hfn").
    iApply ("Hapi" with "[] [] Hp Hq Hw"); done.
  Qed.

  Lemma wp_flags client api :
    fntbl_entry client (impl_client_type_flags api) -∗
    flags_spec model runtime receiver api -∗ flags_spec model runtime receiver client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w Hx) "Hp Hw". iApply (wp_forward_ptr with "Hfn").
    iApply ("Hapi" with "[] Hp Hw"). done.
  Qed.

  Definition field_client field :=
    match field with
    | TypeName => impl_client_type_name | QualName => impl_client_type_qualname
    | FullyQualified => impl_client_type_fullname | ModuleName => impl_client_type_module
    end.

  Lemma wp_field field client api :
    fntbl_entry client (field_client field api) -∗ field_spec model runtime receiver owned_ref field api -∗
    field_spec model runtime receiver owned_ref field client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p x w Hx) "Hp Hw".
    destruct field; iApply (wp_forward_ptr with "Hfn"); iApply ("Hapi" with "[] Hp Hw"); done.
  Qed.

  Definition comparison_client kind :=
    match kind with Rich => impl_client_compare | RichBool => impl_client_compare_bool
                   | UnicodeRich => impl_client_compare_text end.

  Lemma wp_comparison kind client api :
    fntbl_entry client (comparison_client kind api) -∗
    comparison_spec runtime receiver owned_ref comparisons kind api -∗
    comparison_spec runtime receiver owned_ref comparisons kind client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p q i x y op w Hi) "Hp Hq Hw".
    iPoseProof ("Hapi" $! p q i x y op w with "[] Hp Hq Hw") as "Hcall"; first done.
    destruct kind; iApply (wp_forward [("x", PtrOp); ("y", PtrOp); ("op", IntOp i32)]
      client api [val_of_loc p; val_of_loc q; i] with "Hfn Hcall"); (check_forwarder || check_arguments).
  Qed.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable exception_type : W -> E -> loc.

  Definition callback_effect x w item err mid :=
    exists out, apply_call model x None None w out mid /\
      encode_result (@Some O) None out = (item, err).

  Lemma wp_invoke_error client occurred target dec p x w :
    fntbl_entry client (impl_client_invoke_error occurred target dec) -∗
    noargs_spec model runtime receiver owned_ref target -∗
    decref_spec runtime owned_ref release dec -∗ occurred_spec runtime exception_type occurred -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ ∃ item err mid after,
      ⌜callback_effect x w item err mid⌝ ∗ ⌜drop_effect release item err mid after⌝ ∗
      ⌜indicator_value exception_type after err v⌝ ∗ runtime after err }}.
  Proof.
    iIntros "Hfn #Hcall #Hdec #Hoccurred Hp Hw".
    iApply (wp_discard runtime receiver owned_ref release exception_type
      (callback_effect x w) client occurred target dec p x with "Hfn Hdec Hoccurred").
    iApply (wp_wand with "(Hcall Hp Hw)"). iIntros (v) "[$ Hpost]".
    iDestruct "Hpost" as (out mid Hout) "Hresult". rewrite /new_ref_result.
    destruct (encode_result (@Some O) None out) as [item err] eqn:Hencoded.
    iExists item, err, mid. iFrame. iPureIntro. exists out. auto.
  Qed.

  (* The C API types the result of PyObject_Type as PyObject * and
     the field getter argument as PyTypeObject *. Its precondition is
     exactly the type evidence produced by PyObject_Type. *)
  Lemma wp_type_name_cast client api :
    fntbl_entry client (impl_client_type_name_cast api) -∗
    field_spec model runtime receiver owned_ref TypeName api -∗
    field_spec model runtime receiver owned_ref TypeName client.
  Proof.
    iIntros "#Hfn #Hapi !>" (p cls w Hcls) "Hp Hw".
    iPoseProof ("Hapi" $! p cls w with "[//] Hp Hw") as "Hcall".
    iApply (wp_unary with "Hfn"). iIntros (frame blocks Hframe) "Harg".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Hframe with "Harg"). iIntros "Harg".
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (r) "Hr". iApply wps_return.
    iFrame "Hr". by iApply (forget_pointer with "Harg").
  Qed.

  Lemma wp_actual_type_name client make get drop api p x w :
    fntbl_entry client (impl_client_actual_type_name make drop get) -∗
    fntbl_entry get (impl_client_type_name_cast api) -∗
    type_spec model runtime receiver owned_ref make -∗
    field_spec model runtime receiver owned_ref TypeName api -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (inspect_type model release TypeName x w) v }}.
  Proof.
    iIntros "Hfn Hhelper Hmake Hapi Hdrop Hloan Hp Hw".
    iPoseProof (wp_type_name_cast with "Hhelper Hapi") as "Hget".
    iApply (wp_inspect_calls model runtime receiver owned_ref release client make get drop
      TypeName p x w with "Hfn Hmake Hget Hdrop Hloan Hp Hw").
  Qed.
End Clients.

Section KnownTypes.
  Context `{!refinedcG Σ} {W O E : Type} `{!EqDecision O}.
  Variable m : check_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Corollary wp_client_exact_instance client api p q x cls w :
    actual_type (base m) w x = cls ->
    fntbl_entry client (impl_client_instance api) -∗
    test_spec (tested_calls m) runtime receiver InstanceTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some 1⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None }}.
  Proof.
    iIntros (Hcls) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_test _ _ _ InstanceTest with "Hfn Hapi") as "H".
    iApply (wp_exact_instance m runtime receiver client p q x cls w Hcls with "H Hp Hq Hw").
  Qed.

  Corollary wp_client_plain_subclass client api p q x cls w :
    actual_type (base m) w cls = metatype m -> is_type (base m) w x ->
    fntbl_entry client (impl_client_subclass api) -∗
    test_spec (tested_calls m) runtime receiver SubclassTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    WP call_pair client p q {{ v, ⌜val_to_Z v i32 = Some (bool_code (subtype (base m) w x cls))⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None }}.
  Proof.
    iIntros (Hmeta Hx) "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_test _ _ _ SubclassTest with "Hfn Hapi") as "H".
    iApply (wp_plain_subclass m runtime receiver client p q x cls w Hmeta Hx with "H Hp Hq Hw").
  Qed.
End KnownTypes.
