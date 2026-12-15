From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef.
From SnakeEyes.CAPI Require Import Unary Forward.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck CFunctionFrame CFunctionStorage
  VectorCallCode VectorFields VectorFunction.

Local Open Scope string_scope.

Section Builtin.
  Context `{!refinedcG Σ}.

  (* PyCFunctionObject and PyCMethodObject place the instance pointer
     at byte 48. The actual type record supplies the offset and flag. *)
  Definition builtin_vector_class e c flags : iProp Σ :=
    (⌜feature flags vector_bit = true⌝ ∗ type_flags (allocation_type e c) flags ∗
      int_field (allocation_type e c) struct__typeobject "tp_vectorcall_offset" i64 48)%I.

  Definition builtin_vector_info e c flags := VectorInfo (allocation_type e c) flags 48 1.

  Lemma initialized_vector_fields e c flags p a target :
    vector_entry e c = pointer target ->
    initialized_method e c p a -∗ builtin_vector_class e c flags -∗
    vector_fields p target (builtin_vector_info e c flags) ∗
      (vector_fields p target (builtin_vector_info e c flags) -∗
        initialized_method e c p a ∗ builtin_vector_class e c flags).
  Proof.
    iIntros (Htarget) "(%Hp & Htype & (#Hbounds & Hdef & Hself & Hmod & Hweak & Hword) & Hcls)
      (%Hbit & Hflags & Hoff)".
    iDestruct "Hword" as "[%Hword Hword]".
    rewrite /vector_fields /builtin_vector_info /= Hbit /vector_word /vector_field
      offset_loc_sz1; last done.
    iEval (rewrite Htarget) in "Hword".
    iSplitL "Htype Hflags Hoff Hword"; first by iFrame.
    iIntros "(Htype & Hflags & _ & Hoff & Hword)".
    rewrite /initialized_method /filled_fields /temporary Htarget. iFrame. by iFrame "Hbounds".
  Qed.

  Theorem wp_builtin_vector_function env api e c flags p a target :
    vector_entry e c = pointer target ->
    fntbl_entry api (impl_PyVectorcall_Function (vc_inline env)) -∗
    vector_inline_entries env -∗
    reads_ptr (initialized_method e c p a ∗ builtin_vector_class e c flags)
      (call_ptr api p) (pointer target).
  Proof.
    iIntros (Htarget) "#Hfn #Hentries". iIntros "!>" (Φ) "[Hobj Hclass] Hnext".
    iDestruct (initialized_vector_fields _ _ _ _ _ _ Htarget with "Hobj Hclass")
      as "[Hfields Hclose]".
    iApply (wp_forward [("callable", PtrOp)] api (vc_inline env) [val_of_loc p] with "Hfn");
      [check_forwarder|check_arguments|].
    iPoseProof (read_vector_fields _ p target _ with "Hentries") as "#Hread".
    iApply ("Hread" with "Hfields"). iIntros "Hfields". by iApply ("Hnext" with "(Hclose Hfields)").
  Qed.

  Corollary wp_varargs_vector_function env api e c flags p a :
    c = VarArgs ∨ c = VarKeywords ->
    fntbl_entry api (impl_PyVectorcall_Function (vc_inline env)) -∗
    vector_inline_entries env -∗
    reads_ptr (initialized_method e c p a ∗ builtin_vector_class e c flags)
      (call_ptr api p) NULL_loc.
  Proof.
    intros Hvar. apply (wp_builtin_vector_function env api e c flags p a None).
    by destruct Hvar as [->| ->].
  Qed.
End Builtin.
