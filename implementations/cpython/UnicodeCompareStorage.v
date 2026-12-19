From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import TruthDispatch MemCompare UnicodeOrder UnicodeTypeLoan
  UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan UnicodeTailSources
  UnicodeComparePlan UnicodeCompareBody UnicodeCompareCase UnicodeCompareWords UnicodeCompareCheck
  UnicodeComparePublic UnicodeCompareRows UnicodeCompareLifetime.

Local Open Scope Z_scope.

Lemma uo_encoding s t :
  val_to_Z (i2v (compare_text s t) i32) i32 = Some (compare_text s t).
Proof. rewrite -(uo_sign s t). by destruct (compare_text s t). Qed.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition uo_input e links p x s :=
    (⌜uj_text x s ∧ ul_aligned (ui_payload p x) (ui_class x)⌝ ∗ uo_entries e links x)%I.

  Definition uo_rows e links p q x y s t R P :=
    (uo_input e links p x s ∗ uo_input e links q y t ∗
      ut_sources p q x y P ∗ uo_anchor x y s R)%I.

  Lemma wp_uo_rows worker e links p q x y s t R P :
    fntbl_entry worker (uo_body e) -∗ uo_support e (uo_path x y) -∗ valid_pointer R p -∗
    uo_rows e links p q x y s t R P -∗ R -∗ P -∗
    WP call_pair worker p q {{ v, ⌜val_to_Z v i32 = Some (compare_text s t)⌝ ∗ R ∗ P }}.
  Proof.
    iIntros "Hbody Hlib #Hlive ((%Hx & Hex) & (%Hy & Hey) & (#Hl & #Hr & #Hraw) & Hanchor) HR HP".
    destruct Hx as [Hx Hxp]. destruct Hy as [Hy Hyp].
    iPoseProof (uo_row_access _ _ _ _ _ R _ Hx with "Hex Hl") as "Hx".
    iPoseProof (uo_row_access _ _ _ _ _ R _ Hy with "Hey Hr") as "Hy".
    iPoseProof (uo_loan_sources _ _ _ _ _ _ _ _ Hx Hy with "Hraw Hlive Hanchor") as "Hloan".
    iPoseProof (wp_unicode_compare _ _ _ _ _ _ _ _ _ _ _
      (uo_row_native _ _ _ Hx Hxp) (uo_row_native _ _ _ Hy Hyp)
      with "Hbody Hlib Hx Hy Hloan [$HP $HR]") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & HP & HR)".
    iFrame "HP HR". iPureIntro. by apply uo_encoding.
  Qed.

  Definition uo_api_table api f :=
    (fntbl_entry api (uo_export f) ∗ unicode_type_entries (uo_types f))%I.

  (* The shortcut does not even require a readable string header or a
     linked comparison worker. The one type loan is shared by both tests. *)
  Lemma wp_compare_self api f p R :
    uo_api_table api f -∗ unicode_type_loan p R -∗ R -∗
    WP call_pair api p p {{ v, ⌜v = i2v 0 i32⌝ ∗ R }}.
  Proof.
    iIntros "[Hapi #Htypes] #Hloan HR".
    iApply (wp_PyUnicode_Compare with "Hapi").
    iApply (uo_valid with "Htypes Hloan Hloan HR").
    rewrite bool_decide_true; last done. by iIntros "$".
  Qed.

  Definition uo_program api f e :=
    (uo_api_table api f ∗ fntbl_entry (uo_worker f) (uo_body e))%I.

  Definition uo_libraries e :=
    (mem_compare (uo_bytes e) ∗ wide_compare (uo_wide e))%I.

  Lemma uo_libraries_use e arm : uo_libraries e -∗ uo_support e arm.
  Proof. destruct arm; by iIntros "[#Hb #Hw]". Qed.

  Definition uo_operands e links (p q : loc) s t R P :=
    (unicode_type_loan p R ∗ unicode_type_loan q R ∗
      if bool_decide (p.2 = q.2) then ⌜s = t⌝
      else ∃ x y, uo_rows e links p q x y s t R P)%I.

  Theorem wp_compare_storage api f e links p q s t R P :
    uo_program api f e -∗ uo_libraries e -∗
    uo_operands e links p q s t R P -∗ R -∗ P -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v i32 = Some (compare_text s t)⌝ ∗ R ∗ P }}.
  Proof.
    iIntros "([Hapi #Htypes] & Hbody) Hlib (#Hloan & Hty & Hdata) HR HP".
    iApply (wp_PyUnicode_Compare with "Hapi").
    iApply (uo_valid with "Htypes Hloan Hty HR").
    iIntros "HR". destruct (bool_decide (p.2 = q.2)).
    - iDestruct "Hdata" as %Heq. rewrite (proj2 (cmp_equal s t) Heq). by iFrame.
    - iDestruct "Hdata" as (x y) "Hrows".
      iPoseProof (unicode_member_live _ p R with "Htypes Hloan") as "[_ #Hlive]".
      iApply (wp_uo_rows with "Hbody [Hlib] Hlive Hrows HR HP"). by iApply uo_libraries_use.
  Qed.
End Storage.
