From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Thread Indicator CheckCallFrame CheckCall VectorFields
  VectorDispatch VectorCopyModel VectorCallCode MakeTpCallFrame MakeTpCall.

Section Wiring.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable vector : vector_symbols.
  Variable e : mt_symbols.
  Variable t tls : loc.
  Variable checker : check_symbols.

  (* Share Py_TYPE and the entire result checker with vector dispatch.
     In particular the two paths observe the same pending indicator.
     No entry for the ternary callback is selected ahead of the load. *)
  Definition mt_vector_code :=
    (⌜mt_type e = vc_type vector ∧ mt_check e = vc_check vector⌝ ∗
      vector_model_code tls vector checker ∗ fntbl_entry (vc_fallback vector) (mt_body e))%I.

  Theorem link_mt_vector :
    mt_vector_code -∗ thread_access runtime tls t -∗ indicator_access runtime class t -∗
    check_live runtime owned -∗
    thread_get runtime (vc_get vector) t ∗ vd_entries runtime owned vector t ∗
    mt_entries e (vc_fallback vector) ∗ fntbl_entry (mt_check e) (check_body checker) ∗
    check_entries runtime class checker t (vc_type vector).
  Proof.
    iIntros "(%Hsame & Hmodel & Hfallback) Htls Hindicator Hlive".
    destruct Hsame as [Htype Hchecker].
    iDestruct (link_vector_model with "Hmodel")
      as "(#Hget & #Hdispatch & #Hinline & #Hcount & #Hcheck & #Hoccurred)".
    iAssert (fntbl_entry (vc_type vector) VectorCallCode.impl_Py_TYPE) as "#Htype".
    { iDestruct "Hinline" as "(_ & _ & $ & _)". }
    iAssert (check_entries runtime class checker t (vc_type vector)) as "#Hentries".
    { rewrite /check_entries. iFrame "Hoccurred". iSplitR; [iExact "Htype"|iExact "Hindicator"]. }
    iSplitL "Htls"; first by iApply (wp__PyThreadState_GET with "Hget Htls").
    iSplitL "Hlive".
    { by iApply (link_vector_dispatch with "Hdispatch Hinline Hcount Hcheck Hentries Hlive"). }
    rewrite /mt_entries Htype Hchecker. iFrame "Hfallback Hcheck Hentries". iExact "Htype".
  Qed.
End Wiring.
