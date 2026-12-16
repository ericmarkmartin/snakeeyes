From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen ObjectDropType TupleFreeCode
  TupleFreeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  (* A rejected cache insertion reloads the dynamic type after all
     element destructors have run. The free callback receives the
     resources used by that read, and can consume the entire block. *)
  Definition free_tuple e p (Q : iProp Σ) :=
    (∃ t free P, reads_ptr P (call_ptr (td_type e) p) t ∗ P ∗ free_slot t free ∗
      (P -∗ free_slot t free -∗ WP call_ptr free p {{ _, Q }}))%I.

  Definition dispose_tuple e p (Q : iProp Σ) :=
    (WP call_ptr (td_push e) p {{ v, ∃ z, ⌜val_to_Z v i32 = Some z⌝ ∗
      if decide (z = 0) then free_tuple e p Q else Q }})%I.

  Lemma wps_free_tuple e f p Q Φ :
    pointer_word (df_op f) p -∗ free_tuple e p Q -∗
    (df_op f ↦|void*| -∗ Q -∗ WPs Goto "#9" {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#12" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros "Ha Hfree Hnext".
    iDestruct "Hfree" as (t free P) "(#Hget & HP & Hfree & Hcall)".
    iPoseProof (read_drop_type _ (df_op f) with "Hget") as "#Htype".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_free" free
      ltac:(by eexists) with "Htype") as "#Hslot".
    iPoseProof (read_cursor (df_op f) p) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    drop_jump. wps_bind. iApply wp_call_bind.
    iApply ("Hslot" with "[$Ha $HP $Hfree]"). iIntros "[[Ha HP] Hfree]". simpl.
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hcall HP Hfree)"). iIntros (v) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply ("Hnext" with "[Ha] HQ"). by iApply forget_word.
  Qed.

  Lemma wps_dispose_tuple e f p Q Φ :
    has_layout_loc (df_op f) void* -> df_op f ↦ val_of_loc p -∗ dispose_tuple e p Q -∗
    (df_op f ↦|void*| -∗ Q -∗ WPs Goto "#9" {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#8" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hpush Hnext".
    drop_jump. wps_bind. iApply wp_right_operand.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hpush"). iIntros (v) "(%z & %Hz & HQ)".
    iApply (wp_int_eq _ _ _ 0 z); [done|done|]. iNext.
    destruct (decide (z = 0)) as [->|Hneq].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_free_tuple with "[$Ha] HQ Hnext").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      drop_jump. iApply ("Hnext" with "[Ha] HQ"). by iApply (forget_pointer with "Ha").
  Qed.
End Drop.
