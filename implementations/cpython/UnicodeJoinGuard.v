From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import Fields Probe ReserveCells SequenceCheck
  FeatureSizes ObjectDropType UCS4Widen UnicodeJoinFrame.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope Z_scope.

Definition uj_test e a :=
  Call (Val (uj_feature e)) [drop_type (uj_type e) a; feature_bit_expr 28].
Definition uj_exact (api base a : loc) :=
  Call (Val api) [@{expr} UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E; Val base].
Definition uj_missing e a := lacks_feature (uj_feature e) (uj_type e) 28 a.

Section Test.
  Context `{!refinedcG Σ}.
  Implicit Types (P Q : iProp Σ).

  (* A pair of checks may share one state P, e.g. when both arguments
     point to the same object or the two objects share a type. *)
  Definition uj_check e p P (ok : bool) :=
    (□ ∀ a, reads_flag (pointer_word a p ∗ P) (uj_missing e a) (negb ok))%I.

  Definition uj_member e p P (ok : bool) :=
    (□ ∀ a, reads_flag (pointer_word a p ∗ P) (uj_test e a) ok)%I.

  Lemma uj_reject e p P ok :
    uj_member e p P ok -∗ uj_check e p P ok.
  Proof.
    iIntros "#Htest !>" (a). by iApply (flag_negate with "Htest").
  Qed.

  Lemma uj_member_from e p t flags P :
    fntbl_entry (uj_feature e) ProtocolCode.impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (uj_type e) p) t -∗
    uj_member e p (P ∗ type_flags t flags) (feature flags (1 ≪ 28)).
  Proof.
    iIntros "#Hfeature #Htype !>" (a).
    iPoseProof (read_drop_type _ a with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 28 ltac:(done) ltac:(done) ltac:(done)
      with "Hfeature Hget") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> (Ha & HP & Hflags)". iFrame. iIntros "[[Ha HP] Hflags]". by iFrame.
  Qed.

  Lemma uj_check_from e p t flags P :
    fntbl_entry (uj_feature e) ProtocolCode.impl_PyType_HasFeature -∗
    reads_ptr P (call_ptr (uj_type e) p) t -∗
    uj_check e p (P ∗ type_flags t flags) (feature flags (1 ≪ 28)).
  Proof.
    iIntros "Htest Hget". iApply uj_reject. by iApply (uj_member_from with "Htest Hget").
  Qed.

  Lemma read_uj_exact api base a p P exact :
    reads_flag P (call_pair api p base) exact -∗
    reads_flag (pointer_word a p ∗ P) (uj_exact api base a) exact.
  Proof.
    iIntros "#Htest !>" (Φ) "[Ha HP] Hnext".
    iPoseProof (read_cursor a p) as "#Hlocal". iPoseProof (read_cast with "Hlocal") as "#Hcast".
    rewrite /uj_exact. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hcast" with "Ha"). iIntros "Ha". iApply @wp_value.
    iApply ("Htest" with "HP"). iIntros (v Hv) "HP".
    by iApply ("Hnext" with "[] [$Ha $HP]").
  Qed.

  Lemma uj_check_loan e p P Q ok :
    (□ (P -∗ Q ∗ (Q -∗ P))) -∗ uj_check e p Q ok -∗ uj_check e p P ok.
  Proof.
    iIntros "#Hloan #Hcheck !>" (a). iApply (flag_access with "[] Hcheck").
    iIntros "!> [Ha HP]". iDestruct ("Hloan" with "HP") as "[HQ Hback]".
    iFrame. iIntros "[Ha HQ]". iFrame "Ha". by iApply "Hback".
  Qed.
End Test.
