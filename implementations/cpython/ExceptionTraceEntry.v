From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Binary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch BufferMethods
  ExceptionTraceFrame ExceptionTraceReturn ExceptionTraceCheck.

Local Open Scope string_scope.

Section Entry.
  Context `{!refinedcG Σ}.

  (* The C NULL branch never calls a type test. The remaining branch
     borrows the type-check resources only until the selected action. *)
  Definition traceback_branch e p q (Φ : val -> iProp Σ) :=
    (if decide (q = NULL_loc) then tb_reject e DeleteTrace (Φ (i2v (-1) i32))
     else ∃ P b, valid_pointer P q ∗
       reads_flag P (call_pair (tb_check e) q (tb_type e)) b ∗
       (⌜b = false⌝ -∗ valid_pointer P (tb_none e)) ∗ P ∗
       (P -∗ tb_selected e p q b Φ))%I.

  Theorem wp_traceback_entry api e p q (Φ : val -> iProp Σ) :
    traceback_entries api e -∗ traceback_branch e p q Φ -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "(Hapi & Hcast & Hfn) Hbranch".
    iApply (wp_traceback_wrapper with "Hapi Hcast").
    iApply (wp_traceback_frame with "Hfn"). iIntros (f Ha Hb) "Ha Hb Hscratch".
    traceback_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    rewrite /traceback_branch. destruct (decide (q = NULL_loc)) as [->|Hnz].
    - iApply (wp_pointer_null with "[]"); first iApply wp_if_precond_null.
      rewrite (bool_decide_true (NULL_loc = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      by iApply (wps_tb_reject _ _ DeleteTrace with "Ha Hb Hscratch Hbranch").
    - iDestruct "Hbranch" as (P b) "(#Hq & #Htest & Hnone & HP & Hnext)".
      iAssert (loc_in_bounds q 0) as "#Hbound". { iDestruct ("Hq" with "HP") as "[$ _]". }
      iApply (wp_pointer_null with "[]"); first by iApply wp_if_precond_alloc.
      rewrite (bool_decide_false (q = NULL_loc)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. traceback_jump.
      by iApply (wps_tb_type _ _ _ _ _ _ _ Ha Hb
        with "Ha Hb Hscratch Hq Htest Hnone HP Hnext").
  Qed.
End Entry.
