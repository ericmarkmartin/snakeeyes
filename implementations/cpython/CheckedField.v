From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SizeDispatch TruthDispatch Probe TypeChecks
  FeatureSizes SetSize ProtocolCode.

(* PyModule and PyCFunction accessors share PyObject_TypeCheck and its
   short circuit for an exact instance of the requested class. *)
Record field_check := FieldCheck {
  field_base : loc;
  field_typecheck : loc;
  field_is_type : loc;
  field_type : loc;
  field_subtype : loc
}.

Definition field_guard check a :=
  negative_test (type_test (field_typecheck check) (field_base check) (object_arg a)).

Section Check.
  Context `{!refinedcG Σ}.

  Definition field_checks check : iProp Σ :=
    (fntbl_entry (field_type check) impl_Py_TYPE ∗
     fntbl_entry (field_is_type check) (impl_Py_IS_TYPE (field_type check)) ∗
     fntbl_entry (field_typecheck check)
       (impl_PyObject_TypeCheck (field_subtype check) (field_is_type check) (field_type check)))%I.

  Definition field_class check h ok : iProp Σ :=
    (∃ t, object_type h t ∗ family_view t (field_base check) (field_subtype check) ok)%I.

  Lemma read_field_guard check a h ok :
    has_layout_loc a void* -> field_checks check -∗
    reads_flag (a ↦ val_of_loc h ∗ field_class check h ok) (field_guard check a) (negb ok).
  Proof.
    iIntros (Ha) "(#Htype & #His & #Hcheck)". iApply flag_negate.
    iIntros "!>" (Φ) "[Ha Hview] Hnext". iDestruct "Hview" as (t) "[Hobj Hfamily]".
    iPoseProof (read_local a h Ha) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Harg".
    iPoseProof (read_PyObject_TypeCheck _ _ _ _ h t (field_base check) ok
      with "Htype His Hcheck") as "#Htest".
    iPoseProof (flag_type_test with "Harg Htest") as "#Hcall".
    iApply ("Hcall" with "[$Ha $Hobj $Hfamily]"). iIntros (v Hv) "[Ha [Hobj Hfamily]]".
    iApply ("Hnext" with "[] [$Ha Hobj Hfamily]"); first done. iExists t. by iFrame.
  Qed.

  Lemma exact_field_class check h :
    object_type h (field_base check) -∗ loc_in_bounds (field_base check) 0 -∗
    alloc_alive_loc (field_base check) -∗ field_class check h true.
  Proof.
    iIntros "Hobj #Hbounds Halive".
    iExists (field_base check). iFrame "Hobj".
    iExists (alloc_alive_loc (field_base check)), false. iFrame "Halive".
    have Heq : same_type (field_base check) (field_base check) = true
      by rewrite /same_type bool_decide_true.
    rewrite Heq. iSplit; first done.
    iSplit; first by iIntros "!> $".
    iSplit; first by iIntros "!> $".
    iIntros "!> %Hfalse". discriminate.
  Qed.
End Check.
