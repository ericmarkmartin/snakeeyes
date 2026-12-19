From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Fields TruthDispatch FieldValidity ReserveCells Probe
  SizeDispatch UnicodeJoinFrame UnicodeJoinGuard UnicodeJoinEmpty UnicodeTypeLoan UnicodeCompareCode.

Local Open Scope Z_scope.

Record uo_public := UOPublic {
  uo_types : uj_symbols;
  uo_exc : loc; uo_fmt : loc; uo_report : loc; uo_worker : loc
}.

Definition uo_export f :=
  impl_PyUnicode_Compare (uo_exc f) (uo_fmt f) (uj_feature (uo_types f))
    (uj_type (uo_types f)) (uo_report f) (uo_worker f).

Definition uo_guard_pair e a b :=
  LogicalAnd (IntOp i32) (IntOp i32) i32 (uj_test e a) (uj_test e b).

Section Tests.
  Context `{!refinedcG Σ}.
  Implicit Types (P L R : iProp Σ).

  Definition uo_checked e p q L R :=
    (∃ P x y, uj_member e p P x ∗ (□ (⌜x = true⌝ -∗ uj_member e q P y)) ∗
      P ∗ (P -∗ if x && y then L else R))%I.

  Lemma uo_guard_read e a b p q P x y :
    uj_member e p P x -∗ (□ (⌜x = true⌝ -∗ uj_member e q P y)) -∗
    reads_flag (pointer_word a p ∗ pointer_word b q ∗ P) (uo_guard_pair e a b) (x && y).
  Proof.
    iIntros "#Hp #Hq". iApply flag_and.
    - iApply (flag_access with "[] Hp").
      iIntros "!> (Ha & Hb & HP)". iFrame "Ha HP". iIntros "[Ha HP]". by iFrame.
    - iIntros "!> %Hx". iPoseProof ("Hq" with "[]") as "#Hright"; first done.
      iApply (flag_access with "[] Hright").
      iIntros "!> (Ha & Hb & HP)". iFrame "Hb HP". iIntros "[Hb HP]". by iFrame.
  Qed.

  Lemma wp_uo_guard e a b p q L R :
    pointer_word a p -∗ pointer_word b q -∗ uo_checked e p q L R -∗
    WP uo_guard_pair e a b {{ r, pointer_word a p ∗ pointer_word b q ∗
      ((⌜val_to_Z r i32 = Some 1⌝ ∗ L) ∨ (⌜val_to_Z r i32 = Some 0⌝ ∗ R)) }}.
  Proof.
    iIntros "Ha Hb (%P & %x & %y & #Hp & #Hq & HP & Hclose)".
    iPoseProof (uo_guard_read _ a b with "Hp Hq") as "#Htest".
    iApply ("Htest" with "[$Ha $Hb $HP]"). iIntros (r Hr) "(Ha & Hb & HP)".
    iFrame "Ha Hb". iSpecialize ("Hclose" with "HP").
    destruct (x && y); [iLeft|iRight]; by iFrame.
  Qed.

  Lemma unicode_member_live e p P :
    unicode_type_entries e -∗ unicode_type_loan p P -∗
    uj_member e p P true ∗ valid_pointer P p.
  Proof.
    iIntros "[#Htype #Hfeature] (%t & %flags & %Hok & #Hloan)".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hx".
    iPoseProof (uj_member_from e _ _ flags with "Hfeature Hx") as "#Hcheck".
    iEval (rewrite Hok) in "Hcheck". iSplit.
    - iIntros "!>" (a). iApply (flag_access with "[] Hcheck").
      iIntros "!> [Ha HP]". iDestruct ("Hloan" with "HP") as "(Hp & Hf & Hback)".
      iFrame "Ha Hp Hf". iIntros "(Ha & Hp & Hf)".
      iFrame "Ha". by iApply ("Hback" with "Hp Hf").
    - iApply (valid_inside P (object_type p t) with "[]"); last by iApply ptr_field_valid.
      iIntros "!> HP". by iDestruct ("Hloan" with "HP") as "[$ _]".
  Qed.

  (* Reusing the same fields on both sides suffices even for aliasing.
     The type checks happen before the pointer comparison. *)
  Lemma uo_valid e p q P L R error :
    unicode_type_entries e -∗ unicode_type_loan p P -∗ unicode_type_loan q P -∗ P -∗
    (P -∗ if bool_decide (p.2 = q.2) then L else R) -∗
    uo_checked e p q (uj_matches p q L R) error.
  Proof.
    iIntros "#Htypes Hp Hq HP Hnext".
    iPoseProof (unicode_member_live with "Htypes Hp") as "[#Hx #Hlivep]".
    iPoseProof (unicode_member_live with "Htypes Hq") as "[#Hy #Hliveq]".
    iExists P, true, true. iFrame "Hx HP". iSplit; first by iIntros "!> _".
    iIntros "HP". iExists P. by iFrame "Hlivep Hliveq HP Hnext".
  Qed.
End Tests.
