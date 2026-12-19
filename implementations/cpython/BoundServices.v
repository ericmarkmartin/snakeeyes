From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Thread TypeCode VectorCallCode VectorFields VectorCopyModel
  VectorDictFrame MakeTpCallFrame MakeTpCallVector BoundCallCode BoundCallFrame BoundEntry BoundVector.

Section Services.
  Context `{!refinedcG Σ}.
  Variable env : vector_symbols.
  Variable mt : mt_symbols.
  Variable dict : dict_symbols.

  (* The public reader and both vector dispatchers use the same
     inline implementation and field layout. The direct tuple path
     has no additional function-result checker obligation. *)
  Definition bc_install vector api size :=
    (fntbl_entry api (bc_body mt dict vector) ∗
      fntbl_entry (vk_function dict) (impl_PyVectorcall_Function (vc_inline env)) ∗
      bc_vector_entries mt dict vector size)%I.

  Lemma link_bound vector api size tls checker :
    bc_install vector api size -∗ mt_vector_code env mt tls checker -∗
    bc_code env mt dict vector api size.
  Proof.
    iIntros "(Hapi & Hget & Hvector) (_ & Hmodel & _)".
    iDestruct (link_vector_model with "Hmodel") as "(_ & _ & Hinline & _)".
    by iFrame.
  Qed.

  Lemma link_bound_public {W E} (runtime : W -> option E -> iProp Σ)
      vector api size tls checker client t :
    fntbl_entry client (impl_PyObject_Call api (vc_get env)) -∗
    bc_install vector api size -∗ mt_vector_code env mt tls checker -∗
    thread_access runtime tls t -∗
    bc_public env mt dict vector api size (vc_get env) client ∗
    thread_get runtime (vc_get env) t.
  Proof.
    iIntros "Hclient Hinstall #Hmodel Htls".
    iSplitL "Hclient Hinstall".
    { iFrame "Hclient". by iApply (link_bound with "Hinstall Hmodel"). }
    iDestruct "Hmodel" as "(_ & Hmodel & _)".
    iDestruct (link_vector_model with "Hmodel") as "[Hget _]".
    by iApply (wp__PyThreadState_GET with "Hget Htls").
  Qed.
End Services.
