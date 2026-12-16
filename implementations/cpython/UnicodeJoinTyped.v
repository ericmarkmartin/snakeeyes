From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck TruthDispatch FieldValidity
  UnicodeJoinFrame UnicodeJoinGuard UnicodeConcatTest UnicodeConcatArguments UnicodeJoinEmpty
  UnicodeEmpty.
Require SnakeEyes.CPython.UnicodeAppendCode SnakeEyes.CPython.ProtocolCode.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Typed.
  Context `{!refinedcG Σ}.
  Implicit Types (P L R B : iProp Σ).

  (* Two successful guards loan the same type-flags field in sequence. *)
  Lemma uc_checked_pair e p q t flags L R :
    feature flags (1 ≪ 28) = true ->
    fntbl_entry (uj_type (uc_common e)) UnicodeAppendCode.impl_Py_TYPE -∗
    fntbl_entry (uj_feature (uc_common e)) ProtocolCode.impl_PyType_HasFeature -∗
    object_type p t -∗ object_type q t -∗ type_flags t flags -∗
    (object_type p t -∗ object_type q t -∗ type_flags t flags -∗ L) -∗ uc_args e p q L R.
  Proof.
    iIntros (Hflag) "#Htype #Hfeature Hp Hq Hflags Hnext".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hx".
    iPoseProof (wp_Py_TYPE _ q t with "Htype") as "#Hy".
    iPoseProof (uj_check_from _ _ _ flags with "Hfeature Hx") as "#Hleft".
    iPoseProof (uj_check_from _ _ _ flags with "Hfeature Hy") as "#Hright".
    iEval (rewrite Hflag) in "Hleft". iEval (rewrite Hflag) in "Hright".
    iApply (uc_try_valid with "Hleft [$Hp $Hflags]"). iIntros "[Hp Hflags]".
    iApply (uc_try_valid with "Hright [$Hq $Hflags]"). iIntros "[Hq Hflags]".
    by iApply ("Hnext" with "Hp Hq Hflags").
  Qed.

  Lemma uj_singleton e rt p q P L R B :
    fntbl_entry (uj_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    valid_pointer P p -∗ valid_pointer P q -∗ valid_pointer P (empty_unicode rt) -∗ P -∗
    (P -∗ if bool_decide (p.2 = (empty_unicode rt).2) then L
          else if bool_decide (q.2 = (empty_unicode rt).2) then R else B) -∗
    uj_pick e p q L R B.
  Proof.
    iIntros "Hfn Hrt #Hp #Hq #Hz HP Hnext".
    iPoseProof (wp_unicode_get_empty with "Hfn Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iExists (empty_unicode rt). iSplit; first done. iExists P. iFrame "Hp Hz HP".
    iIntros "HP". case_bool_decide.
    - by iApply "Hnext".
    - iExists P. by iFrame "Hq Hz HP Hnext".
  Qed.

  Definition uj_pair p q t := (object_type p t ∗ object_type q t)%I.

  Lemma uj_pair_live p q t : ⊢ valid_pointer (uj_pair p q t) p ∗ valid_pointer (uj_pair p q t) q.
  Proof.
    iSplit.
    - iApply (valid_inside (uj_pair p q t) (object_type p t)); last iApply ptr_field_valid.
      by iIntros "!> [$ _]".
    - iApply (valid_inside (uj_pair p q t) (object_type q t)); last iApply ptr_field_valid.
      by iIntros "!> [_ $]".
  Qed.
End Typed.
