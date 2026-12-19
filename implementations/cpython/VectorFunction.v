From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch Stack Forward.
From SnakeEyes.CPython Require Import Fields SizeDispatch Probe SequenceCheck VectorCallCode VectorFields.

Local Open Scope string_scope.

Section Function.
  Context `{!refinedcG Σ}.
  Variable env : vector_symbols.

  (* An enclosing heap proof can keep the exact type, flag and
     offset bytes. The slot is read only if the class opts in. *)
  Definition vector_storage p target info (receiver : iProp Σ) qf vf qo vo : iProp Σ :=
    (receiver ∗ flag_storage (vi_type info) (vi_flags info) qf vf ∗
      if feature (vi_flags info) vector_bit then
        ⌜0 < vi_offset info⌝ ∗
        int_storage (vi_type info) struct__typeobject "tp_vectorcall_offset" i64
          (vi_offset info) qo vo ∗ vector_word p (vi_offset info) target (vi_share info)
      else ⌜target = None⌝)%I.

  Lemma vector_fields_storage p target info :
    vector_fields p target info ⊣⊢ ∃ qf vf qo vo,
      vector_storage p target info (object_type p (vi_type info)) qf vf qo vo.
  Proof.
    rewrite /vector_fields /type_flags /vector_storage /flag_storage int_field_storage.
    destruct (feature (vi_flags info) vector_bit).
    - rewrite int_field_storage. iSplit.
      + iIntros "(Hr & Hf & Hpos & Ho & Hw)".
        iDestruct "Hf" as (qf vf) "Hf". iDestruct "Ho" as (qo vo) "Ho".
        iExists qf,vf,qo,vo. by iFrame.
      + iIntros "H". iDestruct "H" as (qf vf qo vo) "($ & Hf & $ & Ho & $)".
        iSplitL "Hf"; [by iExists qf,vf|by iExists qo,vo].
    - iSplit.
      + iIntros "(Hr & Hf & Hnull)". iDestruct "Hf" as (qf vf) "Hf".
        iExists qf,vf,1%Qp,(@nil mbyte). by iFrame.
      + iIntros "H". iDestruct "H" as (qf vf qo vo) "($ & Hf & $)". by iExists qf,vf.
  Qed.

  Lemma read_vector_storage p target info P qf vf qo vo :
    fntbl_entry (vc_inline env) (vector_inline_body env) -∗
    fntbl_entry (vc_feature env) impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (vc_type env) p) (vi_type info) -∗ copy_word (vc_copy env) -∗
    reads_ptr (vector_storage p target info P qf vf qo vo)
      (call_ptr (vc_inline env) p) (pointer target).
  Proof.
    iIntros "#Hfn #Hfeature #Htype #Hcopy !>" (Φ) "Hview Hnext".
    destruct info as [typ flags off q]. rewrite /vector_storage /=.
    iDestruct "Hview" as "(Hobj & Hflags & Hmember)".
    iApply (wp_vector_inline_frame with "Hfn").
    iIntros (a b c d Ha Hc) "Ha Hb Hc Hd".
    vector_inline_jump. wps_bind.
    iPoseProof (read_receiver_type_from _ _ p typ P Ha with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hobj]"). iIntros "[Ha Hobj]".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first apply val_of_loc_n_length.
    iIntros (Hb) "Hb". wps_bind. iApply wp_right_operand.
    iPoseProof (read_local _ typ Hb) as "#Htyp".
    iPoseProof (read_feature_bit_storage _ _ _ _ flags 11 qf vf with "Hfeature Htyp") as "#Htest"; try done.
    iApply ("Htest" with "[$Hb $Hflags]"). iIntros (v Hv) "[Hb Hflags]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z (feature flags vector_bit))); [done|done|]. iNext.
    destruct (feature flags vector_bit) eqn:Hbit.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      vector_inline_jump. vector_inline_jump. wps_bind.
      iDestruct "Hmember" as "(%Hoff & Hfield & Hword)".
      iApply (read_int_storage _ _ _ struct__typeobject "tp_vectorcall_offset" i64 off qo vo _
        ltac:(by eexists) with "Htyp Hb Hfield").
      iIntros (Hu) "Hb Hfield".
      iApply (wps_store _ _ _ (IntOp i64) with "Hd"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hd) "Hd". wps_bind.
      iApply (wp_vector_copy _ _ _ _ _ _ _ target q _ Ha Hd Hu with "Hcopy Ha Hc Hd Hword").
      iIntros (r) "Ha Hc Hd Hword". iApply wps_exprs. iApply step_fupd_intro; first done.
      iModIntro. wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iApply wps_return. iFrame. iApply "Hnext". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hmember" as %->. vector_inline_jump. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iFrame. iApply "Hnext". by iFrame.
  Qed.

  (* Having the vectorcall feature does not guarantee that this
     particular instance has a non-null function. *)
  Lemma read_vector_fields p target info :
    vector_inline_entries env -∗
    reads_ptr (vector_fields p target info) (call_ptr (vc_inline env) p) (pointer target).
  Proof.
    iIntros "(#Hfn & #Hfeature & #Htype & #Hcopy) !>" (Φ) "Hview Hnext".
    iEval (rewrite vector_fields_storage) in "Hview".
    iDestruct "Hview" as (qf vf qo vo) "Hview".
    iPoseProof (wp_Py_TYPE _ p (vi_type info) with "Htype") as "#Hget".
    iPoseProof (read_vector_storage p target info _ qf vf qo vo
      with "Hfn Hfeature Hget Hcopy") as "#Hread".
    iApply ("Hread" with "Hview"). iIntros "Hview". iApply "Hnext".
    rewrite vector_fields_storage. by iExists qf,vf,qo,vo.
  Qed.

  Theorem wp__PyVectorcall_FunctionInline p target :
    vector_inline_entries env -∗
    reads_ptr (vector_view p target) (call_ptr (vc_inline env) p) (pointer target).
  Proof.
    iIntros "#Hentries !>" (Φ) "Hview Hnext". iDestruct "Hview" as (info) "Hfields".
    iPoseProof (read_vector_fields p target info with "Hentries") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields". iApply "Hnext". by iExists info.
  Qed.

  Theorem wp_PyVectorcall_Function api p target :
    fntbl_entry api (impl_PyVectorcall_Function (vc_inline env)) -∗
    vector_inline_entries env -∗
    reads_ptr (vector_view p target) (call_ptr api p) (pointer target).
  Proof.
    iIntros "#Hapi #Hentries !>" (Φ) "Hview Hnext".
    iApply (wp_forward [("callable", PtrOp)] api (vc_inline env) [val_of_loc p] with "Hapi");
      [check_forwarder|check_arguments|].
    iPoseProof (wp__PyVectorcall_FunctionInline p target with "Hentries") as "#Hread".
    by iApply ("Hread" with "Hview Hnext").
  Qed.
End Function.
