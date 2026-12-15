From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls Comparison.
From SnakeEyes.CPython Require Import CompareFrame RichCompare RichFrame RichModel RichTypes
  RichAttempt RichFallback RichOrder.

Section Dispatch.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.
  Variable t : loc.

  Definition rich_entries : iProp Σ :=
    (rd_class_entries slots runtime receiver env ∗ rd_slot_fields slots runtime receiver ∗
      rd_calls model slots runtime receiver owned env ∗
      rd_defaults model runtime receiver owned env t)%I.

  Theorem wp_do_richcompare cmp :
    rich_agreement model slots ->
    fntbl_entry (cmp_dispatch cmp) (rich_body env) -∗ rich_entries -∗
    cmp_dispatch_spec model runtime receiver owned cmp t.
  Proof.
    iIntros (Hagree) "#Hfn (#Hclasses & #Hfields & #Hcalls & #Hdefaults) !>".
    iIntros (p q i x y op w Hi) "Hp Hq Hw".
    iPoseProof "Hclasses" as "(_ & #Htype & _)".
    iApply (wp_rich_frame env _ t p q i op
      (rd_answer runtime receiver owned p q x y (comparison_body model op x y w)) Hi with "Hfn").
    iIntros (f Hl) "Hargs Hr Hc Hf".
    iApply (wps_rd_start slots runtime receiver env t f p q i x y w _ Hl
      with "Hclasses Hargs Hr Hc Hf [$Hp $Hq $Hw]").
    iIntros "Hstack HP".
    iApply (wps_rd_order model slots runtime receiver owned env t f p q i op x y w Hagree Hl Hi
      with "[$Htype $Hfields $Hcalls] Hdefaults Hstack HP").
  Qed.
End Dispatch.
