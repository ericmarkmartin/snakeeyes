From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch BufferAccess.
From SnakeEyes.CPython Require Import ReferenceWrappers ReserveCells
  ByteArrayConcatFrame ByteArrayConcatRelease.

Local Open Scope string_scope.

Section Done.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (v : val).

  Definition ac_locals s v :=
    (ac_a s ↦|void*| ∗ ac_b s ↦|void*| ∗
     ⌜has_layout_loc (ac_result s) void*⌝ ∗ ac_result s ↦ v ∗
     ⌜is_Some (val_to_loc v)⌝)%I.

  Lemma ac_initial s p q :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗ ac_locals s (val_of_loc NULL_loc).
  Proof.
    iIntros "Ha Hb [%Hc Hc]". iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_word with "Hb") as "Hb". iFrame.
    iPureIntro. split; first done. by rewrite val_to_of_loc.
  Qed.

  Lemma wps_ac_return e s v Φ :
    ac_locals s v -∗ view_space (ac_va s) -∗ view_space (ac_vb s) -∗ Φ v -∗
    WPs Goto "#5" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & %Hc & Hc & %Hv) Hu Hw Hpost". destruct Hv as [p Hv].
    ac_jump. wps_bind. iApply wp_operand.
    iApply (wp_reference_load _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply (wp_cast_loc _ _ _ _ Hv). iNext. iApply wps_return.
    iPoseProof (forget_reference _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.

  Lemma wps_ac_right e s v Φ :
    ac_locals s v -∗ view_space (ac_va s) -∗ ac_close e (ac_vb s) (Φ v) -∗
    WPs Goto "#4" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Hlocals Hu Hclose". ac_jump. iApply (wps_ac_test with "Hclose").
    iIntros (active) "Hbranch". destruct active; ac_jump.
    - wps_bind. iApply (wp_wand with "Hbranch"). iIntros (r) "[Hw Hpost]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_ac_return with "Hlocals Hu Hw Hpost").
    - iDestruct "Hbranch" as "[Hw Hpost]".
      by iApply (wps_ac_return with "Hlocals Hu Hw Hpost").
  Qed.

  Lemma wps_ac_done e s v Φ :
    ac_locals s v -∗ ac_done e s (Φ v) -∗
    WPs Goto "done" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Hlocals Hdone". ac_jump. iApply (wps_ac_test with "Hdone").
    iIntros (active) "Hbranch". destruct active; ac_jump.
    - wps_bind. iApply (wp_wand with "Hbranch"). iIntros (r) "[Hu Hclose]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_ac_right with "Hlocals Hu Hclose").
    - iDestruct "Hbranch" as "[Hu Hclose]".
      by iApply (wps_ac_right with "Hlocals Hu Hclose").
  Qed.
End Done.
