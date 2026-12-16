From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack BufferAccess.
From SnakeEyes.CPython Require Import ReferenceWrappers ReserveCells ByteArrayConcatFrame
  ByteArrayConcatRelease ByteArrayConcatDone ByteArrayConcatError
  BytesConcatFrame BytesConcatPair.

Local Open Scope string_scope.

Section Done.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (v : val).

  Lemma wps_bc_return e s v Φ :
    ac_locals s v -∗ view_space (ac_va s) -∗ view_space (ac_vb s) -∗ Φ v -∗
    WPs Goto "#7" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & %Hc & Hc & %Hv) Hu Hw Hpost". destruct Hv as [p Hv].
    bc_copy_jump. wps_bind.
    iApply (wp_reference_load _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iApply wps_return.
    iPoseProof (forget_reference _ _ _ Hc Hv with "Hc") as "Hc". by iFrame.
  Qed.

  (* Each descriptor is tested again at its own release site. *)
  Lemma wps_bc_right e s v Φ :
    ac_locals s v -∗ view_space (ac_va s) -∗ ac_close (bc_buffers e) (ac_vb s) (Φ v) -∗
    WPs Goto "#6" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Hlocals Hu Hclose". bc_copy_jump. iApply (wps_ac_test with "Hclose").
    iIntros (active) "Hbranch". destruct active; bc_copy_jump.
    - wps_bind. iApply (wp_wand with "Hbranch"). iIntros (r) "[Hw Hpost]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_bc_return with "Hlocals Hu Hw Hpost").
    - iDestruct "Hbranch" as "[Hw Hpost]".
      by iApply (wps_bc_return with "Hlocals Hu Hw Hpost").
  Qed.

  Lemma wps_bc_done e s v Φ :
    ac_locals s v -∗ ac_done (bc_buffers e) s (Φ v) -∗
    WPs Goto "done" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Hlocals Hdone". bc_copy_jump. iApply (wps_ac_test with "Hdone").
    iIntros (active) "Hbranch". destruct active; bc_copy_jump.
    - wps_bind. iApply (wp_wand with "Hbranch"). iIntros (r) "[Hu Hclose]".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      by iApply (wps_bc_right with "Hlocals Hu Hclose").
    - iDestruct "Hbranch" as "[Hu Hclose]".
      by iApply (wps_bc_right with "Hlocals Hu Hclose").
  Qed.

  Lemma wps_bc_error e s p q Φ :
    pointer_word (ac_a s) p -∗ pointer_word (ac_b s) q -∗
    pointer_word (ac_result s) NULL_loc -∗
    ac_diagnostic (bc_buffers e) p q (ac_done (bc_buffers e) s (Φ (val_of_loc NULL_loc))) -∗
    WPs Goto "#20" {{ bc_copy_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hd Herror".
    iPoseProof (wp_ac_report with "Ha Hb Herror") as "Hcall".
    bc_copy_jump. wps_bind. iApply (wp_wand with "Hcall"). iIntros (v) "(Ha & Hb & Hdone)".
    iPoseProof (ac_initial with "Ha Hb Hd") as "Hlocals".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_bc_done with "Hlocals Hdone").
  Qed.
End Done.
