From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import MemCompare UnicodeTypeLoan UnicodeJoinFrame UnicodeConcatTest
  UnicodeJoinSource UnicodeJoinText UnicodeSliceLoan UnicodeSliceSpan
  UnicodeTailCode UnicodeTailFrame UnicodeTailBody UnicodeTailRows UnicodeTailSpan
  UnicodeTailSources UnicodeTailPublic.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (P R : iProp Σ).

  Definition ut_program api worker e checks :=
    (fntbl_entry api (impl_PyUnicode_Tailmatch (uc_ensure checks) worker) ∗
     fntbl_entry (uc_ensure checks) (uc_ensure_body checks) ∗
     unicode_type_entries (uc_common checks) ∗ fntbl_entry worker (ut_body e))%I.

  Definition ut_input e links p x s R :=
    (⌜uj_text x s ∧ ul_aligned (ui_payload p x) (ui_class x)⌝ ∗
      unicode_type_loan p R ∗ ut_entries e links x)%I.

  Definition ut_operands e links p q s t R P :=
    (∃ x y, ⌜ul_sized (ui_class x) s⌝ ∗ ut_input e links p x s R ∗
      ut_input e links q y t R ∗ ut_sources p q x y P)%I.

  (* Both check and payload resources are linear. The worker needs
     no string allocation, including when the two widths differ. *)
  Theorem wp_tailmatch_storage api worker e checks links p q iv jv dv i j dir s t R P :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j -> val_to_Z dv i32 = Some dir ->
    ut_program api worker e checks -∗ mem_compare (ut_compare e) -∗
    ut_operands e links p q s t R P -∗ R -∗ P -∗
    WP search_expr api (p,q,iv,jv,dv) {{ v,
      ⌜val_to_Z v i64 = Some (search (Tail dir) s t i j)⌝ ∗ R ∗ P }}.
  Proof.
    iIntros (Hi Hj Hd) "(#Hapi & #Hensure & #Htype & #Hbody) #Hcmp".
    iIntros "(%x & %y & %Hsize & (%Hx & Htx & Hex) & (%Hy & Hty & Hey) & #Hl & #Hr & #Hraw) HR HP".
    destruct Hx as [Hx Hxp]. destruct Hy as [Hy Hyp].
    iApply (wp_PyUnicode_Tailmatch _ _ _ _ _ _ _ _ _ _ _ _ Hi Hj Hd with "Hapi Hensure").
    iPoseProof (unicode_type_checked with "Htype Htx") as "#Hleft".
    iPoseProof (unicode_type_checked with "Htype Hty") as "#Hright".
    iApply (uc_try_valid with "Hleft HR"). iIntros "HR".
    iApply (uc_try_valid with "Hright HR"). iIntros "HR".
    iPoseProof (ut_view_source _ _ _ _ _ Hx Hxp with "Hex") as "Hx".
    iPoseProof (ut_view_source _ _ _ _ _ Hy Hyp with "Hey") as "Hy".
    iPoseProof (ut_comparable_from _ _ _ _ _ _ _ _ Hx Hy with "Hcmp Hraw") as "Hcompare".
    iPoseProof (ut_lend with "Hl Hx") as "Hx".
    iPoseProof (ut_lend with "Hr Hy") as "Hy".
    iPoseProof (wp_tailmatch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hj Hd Hsize
      with "Hbody Hx Hy Hcompare HP") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[HP %Hv]".
    iExists (search (Tail dir) s t i j). iSplit; first done.
    iIntros (r Hr). by iFrame.
  Qed.
End Storage.
