From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen ReferenceWrappers
  BytesConcatFrame ClearSlot.

Local Open Scope string_scope.

Inductive bc_phase := BCNoRight | BCGetFailure | BCResizeFailure.
Definition bc_select s phase :=
  match phase with BCNoRight => bc_null s | BCGetFailure => bc_failed s | BCResizeFailure => bc_error s end.
Definition bc_clear_pc phase :=
  match phase with BCNoRight => "#29" | BCGetFailure => "#18" | BCResizeFailure => "#8" end.
Definition bc_dec_pc phase :=
  match phase with BCNoRight => "#31" | BCGetFailure => "#20" | BCResizeFailure => "#10" end.
Definition bc_skip_pc phase :=
  match phase with BCNoRight => "#32" | BCGetFailure => "#21" | BCResizeFailure => "#11" end.
Definition bc_loop_pc phase :=
  match phase with BCNoRight => "#28" | BCGetFailure => "#17" | BCResizeFailure => "#7" end.
Definition bc_exit_pc phase :=
  match phase with BCNoRight => "#30" | BCGetFailure => "#19" | BCResizeFailure => "#9" end.

Section Clear.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma bc_take s phase :
    bc_locals s -∗ bc_temps (bc_select s phase) ∗
      (bc_temps (bc_select s phase) -∗ bc_locals s).
  Proof.
    iIntros "(H0 & H1 & H2 & Hrest)". destruct phase; simpl.
    - iFrame "H0". iIntros "H". by iFrame.
    - iFrame "H1". iIntros "H". by iFrame.
    - iFrame "H2". iIntros "H". by iFrame.
  Qed.

  Lemma wps_bc_loop e s phase Φ :
    bc_left s ↦|void*| -∗ bc_right s ↦|void*| -∗ bc_locals s -∗ Φ VOID -∗
    WPs Goto (bc_loop_pc phase) {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hs Hnext".
    iApply (wps_goto _ _ _
      (if{IntOp i32, None}: i2v 0 i32
       then Goto (bc_clear_pc phase) else Goto (bc_exit_pc phase))%E);
      first by destruct phase.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Return VOID)%E); first by destruct phase.
    iNext. iApply wps_return. by iFrame.
  Qed.

  (* The failing resize may have cleared the slot already. The other
     branches clear a live slot before the release can run Python code. *)
  Definition bc_clear e pv p Φ :=
    (if bool_decide (p = NULL_loc) then pointer_word pv p -∗ Φ VOID
     else loc_in_bounds p 0 ∗
       (pointer_word pv NULL_loc -∗ WP call_ptr (bc_dec e) p {{ _, Φ VOID }}))%I.

  Lemma wps_bc_clear e s phase pv p Φ :
    pointer_word (bc_left s) pv -∗ bc_right s ↦|void*| -∗ bc_locals s -∗
    pointer_word pv p -∗ bc_clear e pv p Φ -∗
    WPs Goto (bc_clear_pc phase) {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hs Hp Hcall". set t := bc_select s phase.
    iDestruct (bc_take s phase with "Hs") as "[Ht Hback]".
    iApply (wps_goto _ _ _ (clear_load t (bc_left s) (bc_dec_pc phase) (bc_skip_pc phase)));
      first by destruct phase.
    iNext. iApply (wps_clear_slot _ _ _ _ (bc_dec e) _ _ (bc_loop_pc phase) _ (Φ VOID) with "Ha Hp Ht Hcall");
      [by destruct phase|by destruct phase|].
    iIntros "Ha Ht Hpost". by iApply (wps_bc_loop with "Ha Hb (Hback Ht) Hpost").
  Qed.
End Clear.
