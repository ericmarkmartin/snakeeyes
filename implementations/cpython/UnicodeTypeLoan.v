From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck TruthDispatch
  UnicodeJoinFrame UnicodeJoinGuard.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.

Local Open Scope Z_scope.

Section TypeLoan.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* Objects with the same type may share its flags word. A single
     object passed twice may also share the ob_type word itself. *)
  Definition unicode_type_loan p P :=
    (∃ t flags, ⌜feature flags (1 ≪ 28) = true⌝ ∗
      □ (P -∗ object_type p t ∗ type_flags t flags ∗
        (object_type p t -∗ type_flags t flags -∗ P)))%I.

  Definition unicode_type_entries e :=
    (fntbl_entry (uj_type e) UnicodeAppendCode.impl_Py_TYPE ∗
      fntbl_entry (uj_feature e) ProtocolCode.impl_PyType_HasFeature)%I.

  Lemma unicode_type_fields p t flags :
    feature flags (1 ≪ 28) = true ->
    ⊢ unicode_type_loan p (object_type p t ∗ type_flags t flags).
  Proof.
    intros H. iExists t, flags. iSplit; first done.
    iIntros "!> [Hp Hf]". iFrame "Hp Hf". iIntros "Hp Hf". by iFrame.
  Qed.

  Lemma unicode_same_type p q t flags :
    feature flags (1 ≪ 28) = true ->
    let P := (object_type p t ∗ object_type q t ∗ type_flags t flags)%I in
    ⊢ unicode_type_loan p P ∗ unicode_type_loan q P.
  Proof.
    intros H P. iSplit; iExists t, flags; (iSplit; first done);
      iIntros "!> (Hp & Hq & Hf)".
    - iFrame "Hp Hf". iIntros "Hp Hf". by iFrame.
    - iFrame "Hq Hf". iIntros "Hq Hf". by iFrame.
  Qed.

  Lemma unicode_type_checked e p P :
    unicode_type_entries e -∗ unicode_type_loan p P -∗ uj_check e p P true.
  Proof.
    iIntros "[#Htype #Hfeature] (%t & %flags & %Hok & #Hloan)".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hx".
    iPoseProof (uj_check_from e _ _ flags with "Hfeature Hx") as "#Hcheck".
    iEval (rewrite Hok) in "Hcheck". iApply (uj_check_loan with "[] Hcheck").
    iIntros "!> HP". iDestruct ("Hloan" with "HP") as "(Hp & Hf & Hback)".
    iFrame "Hp Hf". iIntros "[Hp Hf]". by iApply ("Hback" with "Hp Hf").
  Qed.
End TypeLoan.
