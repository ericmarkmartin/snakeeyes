From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells ReferenceTemps UCS4Widen ReferenceWrappers
  BytesConcatFrame BytesConcatTemps.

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
    iApply (wps_goto _ _ _
      (Val (bc_dst t) <-{PtrOp} &(!{PtrOp} (Val (bc_left s)));
       Val (bc_old t) <-{PtrOp} use{PtrOp} (!{PtrOp} (Val (bc_dst t)));
       if{IntOp i32, None}: (use{PtrOp} (Val (bc_old t))) !={PtrOp, PtrOp, i32} (Val NULL_loc)
       then Goto (bc_dec_pc phase) else Goto (bc_skip_pc phase))%E);
      first by destruct phase.
    iNext. iApply (wps_bc_save with "Ha Hp Ht"). iIntros "Ha Hp Hd Ho".
    iPoseProof (forget_word with "Ha") as "Ha".
    wps_bind. iApply wp_left_operand. iApply (read_cursor with "Ho"). iIntros "Ho".
    rewrite /bc_clear. case_bool_decide as Hz.
    - subst p. iApply (wp_reference_test _ _ _ (val_to_of_loc NULL_loc));
        first iApply wp_if_precond_null.
      rewrite bool_decide_false; last naive_solver.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply (wps_goto _ _ _ (Goto (bc_loop_pc phase))); first by destruct phase.
      iNext. iApply (wps_bc_loop with "Ha Hb [Hback Hd Ho] (Hcall Hp)").
      iApply "Hback". iSplitL "Hd"; by iApply forget_word.
    - iDestruct "Hcall" as "[#Hbound Hcall]".
      iApply (wp_reference_test _ _ _ (val_to_of_loc p));
        first by iApply wp_if_precond_alloc.
      rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _
        (!{PtrOp} (Val (bc_dst t)) <-{PtrOp} Val NULL_loc;
         expr: release_local (bc_dec e) (bc_old t); Goto (bc_loop_pc phase))%E);
        first by destruct phase.
      iNext. iApply (wps_bc_change _ _ _ _ _ (Φ VOID) with "Hp Hd Ho Hcall").
      iIntros "Ht Hpost". by iApply (wps_bc_loop with "Ha Hb (Hback Ht) Hpost").
  Qed.
End Clear.
