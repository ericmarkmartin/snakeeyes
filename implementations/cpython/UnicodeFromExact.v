From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck TypeChecks FieldValidity
  ReferenceCode ReferenceWrappers Retain UnicodeJoinFrame UnicodeFromObject.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.
Require SnakeEyes.Examples.Text.Code.

Section Exact.
  Context `{!refinedcG Σ}.
  Implicit Types (Q : iProp Σ).

  Definition uf_exact_entries e f :=
    (fntbl_entry (uc_from e) (uf_body e f) ∗
      fntbl_entry (uj_type (uc_common e)) UnicodeAppendCode.impl_Py_TYPE ∗
      fntbl_entry (uf_exact f) (ProtocolCode.impl_Py_IS_TYPE (uj_type (uc_common e))) ∗
      ∃ inc, fntbl_entry (uf_retain f) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* Comparison uses the concrete PyUnicode_Type address. The flags
     word only witnesses the liveness of that address on the exact
     branch. The body does not call PyType_HasFeature. *)
  Theorem wp_from_exact e f p flags Q :
    uf_exact_entries e f -∗ object_type p (uf_type f) -∗ type_flags (uf_type f) flags -∗
    can_retain p Q -∗ WP call_ptr (uc_from e) p {{ v, ⌜v = val_of_loc p⌝ ∗
      object_type p (uf_type f) ∗ type_flags (uf_type f) flags ∗ Q }}.
  Proof.
    iIntros "(Hfn & Htype & His & %inc & Hnew & Hinc) Hp Hflags Hretain".
    iPoseProof (int_field_valid (uf_type f) ProtocolCode.struct__typeobject "tp_flags" u64 flags) as "#Hvalid".
    iPoseProof (read_Py_IS_TYPE _ _ p with "Hvalid Hvalid Htype His") as "#Htest".
    iEval (rewrite /same_type bool_decide_eq_true_2; last done) in "Htest".
    iApply (wp_PyUnicode_FromObject with "Hfn").
    iExists (object_type p (uf_type f) ∗ type_flags (uf_type f) flags)%I, true.
    iFrame "Htest Hp Hflags". iIntros "[Hp Hflags]".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc p) with "Hnew").
    iPoseProof (wp_retain with "Hinc Hretain") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "HQ". by iFrame.
  Qed.

  Theorem wp_client_from_exact client e f p flags Q :
    fntbl_entry client (Code.impl_client_from_object (uc_from e)) -∗
    uf_exact_entries e f -∗ object_type p (uf_type f) -∗ type_flags (uf_type f) flags -∗
    can_retain p Q -∗ WP call_ptr client p {{ v, ⌜v = val_of_loc p⌝ ∗
      object_type p (uf_type f) ∗ type_flags (uf_type f) flags ∗ Q }}.
  Proof.
    iIntros "Hclient Hcode Hp Hflags Hretain".
    iApply (wp_forward_ptr with "Hclient"). by iApply (wp_from_exact with "Hcode Hp Hflags Hretain").
  Qed.
End Exact.
