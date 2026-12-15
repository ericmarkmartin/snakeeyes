From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import MemCopyModel VectorCallCode VectorFields VectorCountCode
  ExceptionCode CheckCallFrame VectorMethodCounts.

Section Copy.
  Context `{!refinedcG Σ}.

  Lemma wp_copy_word_model api :
    fntbl_entry api memcpy_body -∗ copy_word api.
  Proof.
    iIntros "#Hapi !>" (dst src q v n Hv Hn) "Hd Hs".
    iDestruct "Hd" as (old) "(%Hold & _ & Hd)".
    change (length old = 8%nat) in Hold. change (length v = 8%nat) in Hv.
    iPoseProof (wp_memcpy_bytes api dst src n q v old ltac:(congruence) ltac:(by rewrite Hv)
      with "Hapi Hd Hs") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(-> & $ & $)".
    iPureIntro. apply val_to_of_loc.
  Qed.

  (* Concrete function entries suffice for every call made by the
     direct dispatcher up to invocation of the registered callback. *)
  Definition vector_model_code tls env checker : iProp Σ :=
    (fntbl_entry (vc_get env) (impl__PyThreadState_GET tls) ∗
      fntbl_entry (vc_dispatch env) (vector_dispatch_body env) ∗
      fntbl_entry (vc_inline env) (vector_inline_body env) ∗
      fntbl_entry (vc_feature env) VectorCallCode.impl_PyType_HasFeature ∗
      fntbl_entry (vc_type env) VectorCallCode.impl_Py_TYPE ∗
      fntbl_entry (vc_copy env) memcpy_body ∗
      fntbl_entry (vc_count env) impl__PyVectorcall_NARGS ∗
      fntbl_entry (vc_check env) (check_body checker) ∗
      fntbl_entry (ck_occurred checker) (impl__PyErr_Occurred (vc_type env)))%I.

  Lemma link_vector_model tls env checker :
    vector_model_code tls env checker -∗ vector_code tls env checker.
  Proof.
    iIntros "($ & $ & Hinline & Hfeature & Htype & Hcopy & $ & $ & $)".
    iFrame "Hinline Hfeature Htype". by iApply (wp_copy_word_model with "Hcopy").
  Qed.
End Copy.
