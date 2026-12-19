From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import TypeCode VectorCallCode VectorFields VectorDispatch
  VectorCopyModel VectorDictFrame VectorDict MakeTpCallFrame MakeTpCallVector
  Indicator CheckCall ReserveFields IndexError Payload PrependFrame PrependCopy Prepend.
Require SnakeEyes.CPython.MemoryErrorCode SnakeEyes.CPython.PrependCode.

Local Open Scope string_scope.

Section Services.
  Context `{!refinedcG Σ}.
  Variable env : vector_symbols.
  Variable mt : mt_symbols.
  Variable dict : dict_symbols.
  Variable e : pp_symbols.

  (* When entered from the no-argument dispatcher, use the very same
     memcpy implementation, tuple reader and vector fields. The result
     checker operates on the nested thread state at this call depth. *)
  Definition pp_code api size :=
    (⌜pp_copy e = vc_copy env ∧ pp_size e = mt_tuple_size mt⌝ ∗
      fntbl_entry api (pp_body e) ∗
      fntbl_entry (pp_size e) (TypeCode.impl_PyTuple_GET_SIZE size) ∗
      fntbl_entry size TypeCode.impl_Py_SIZE ∗
      fntbl_entry (pp_invoke e) (vk_body env dict) ∗
      fntbl_entry (vk_function dict) (impl_PyVectorcall_Function (vc_inline env)))%I.

  Lemma link_prepend {W O E} (runtime : W -> option E -> iProp Σ)
      (owned : loc -> O -> iProp Σ) class t api size tls checker :
    pp_code api size -∗ mt_vector_code env mt tls checker -∗
    indicator_access runtime class t -∗ check_live runtime owned -∗
    pp_entries e api size ∗ vk_entries runtime owned env t dict (pp_invoke e).
  Proof.
    iIntros "(%Hsame & Hfn & Hlen & Hsize & Hdict & Hgetter) (_ & #Hvector & _) Haccess Hlive".
    destruct Hsame as [Hcopy _].
    iSplitL "Hfn Hlen Hsize".
    { rewrite /pp_entries Hcopy. iFrame.
      iDestruct "Hvector" as "(_ & _ & _ & _ & _ & $ & _)". }
    iDestruct (link_vector_model with "Hvector") as
      "(_ & _ & #Hinline & Hcount & Hcheck & Hoccurred)".
    iFrame "Hdict Hgetter Hinline Hcount".
    iApply (wp__Py_CheckFunctionResult runtime owned class checker t (vc_check env) (vc_type env)
      with "Hcheck [Hoccurred Haccess] Hlive").
    iFrame "Hoccurred Haccess". iDestruct "Hinline" as "(_ & _ & $ & _)".
  Qed.

  (* The zero-byte copy only needs the address of the inline member.
     The singleton count alone does not imply its logical length. *)
  Lemma pp_empty_tuple rt :
    loc_in_bounds rt (ly_size MemoryErrorCode.struct_runtime) -∗
    var_size (empty_tuple rt) 0 -∗ pp_tuple (empty_tuple rt) 1 [].
  Proof.
    iIntros "#Hrt Hsize".
    iPoseProof (subobject_bound rt MemoryErrorCode.struct_runtime "static_objects"
      MemoryErrorCode.struct_statics ltac:(by eexists) with "Hrt") as "#Hs".
    iPoseProof (subobject_bound _ MemoryErrorCode.struct_statics "singletons"
      MemoryErrorCode.struct_singletons ltac:(by eexists) with "Hs") as "#Hss".
    iPoseProof (subobject_bound _ MemoryErrorCode.struct_singletons "tuple_empty"
      MemoryErrorCode.struct_tuple ltac:(by eexists) with "Hss") as "#Htuple".
    iSplit; first iExact "Htuple". iFrame "Hsize".
    rewrite /ListSlots.list_bytes heap_mapsto_nil.
    iPoseProof (subobject_bound (empty_tuple rt) PrependCode.struct_tupleobject "ob_item"
      (mk_array_layout void* 1) ltac:(by eexists) with "Htuple") as "#Hitem".
    iApply (loc_in_bounds_shorten with "Hitem"). lia.
  Qed.
End Services.
