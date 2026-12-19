From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ReferenceTemps ExceptionFieldCell
  ExceptionSave ExceptionTraceFrame ExceptionTraceReturn.

Local Open Scope string_scope.

Section Clear.
  Context `{!refinedcG Σ}.

  (* Py_CLEAR leaves an empty cell alone. On a non-null field it
     first stores NULL and then calls the non-null decrement. *)
  Definition tb_clear e p (Q : iProp Σ) :=
    (∃ raw r, ⌜val_to_loc raw = Some r⌝ ∗ wp_if_precond r ∗ exception_cell p Trace raw ∗
      if decide (r = NULL_loc) then exception_cell p Trace raw -∗ Q
      else exception_cell p Trace NULL -∗ WP Call (Val (tb_dec e)) [Val raw] {{ _, Q }})%I.

  Lemma wps_tb_clear_finish e f (Φ : val -> iProp Σ) :
    tb_self f ↦|void*| -∗ tb_arg f ↦|void*| -∗ tb_scratch f -∗ Φ (i2v 0 i32) -∗
    WPs Goto "#9" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros "Ha Hb Hscratch Hout".
    traceback_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done. traceback_jump.
    by iApply (wps_tb_success with "Ha Hb Hscratch Hout").
  Qed.

  Lemma wps_tb_clear e f p (Φ : val -> iProp Σ) :
    has_layout_loc (tb_self f) void* ->
    tb_self f ↦ val_of_loc p -∗ tb_arg f ↦|void*| -∗ tb_scratch f -∗
    tb_clear e p (Φ (i2v 0 i32)) -∗
    WPs Goto "#8" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros (Ha) "Ha Hb (Hu & (Ho & Hd) & Hstore) (%raw & %r & %Hr & Htest & Hcell & Hnext)".
    traceback_jump. traceback_jump.
    iApply (wps_save_exception_field _ _ _ _ Trace _ _ _ _ Ha with "Ha Hd Ho Hcell").
    iIntros (Ho Hd) "Ha Hd Ho Hcell".
    wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Ho Hr with "Ho"). iIntros "Ho".
    iApply (wp_reference_test _ _ _ Hr with "Htest").
    destruct (decide (r = NULL_loc)) as [->|Hnz].
    - rewrite (bool_decide_false (NULL_loc <> NULL_loc)); last by intros Hcontra; apply Hcontra.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      traceback_jump.
      iPoseProof (forget_reference _ _ _ Ho Hr with "Ho") as "Ho".
      iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
      by iApply (wps_tb_clear_finish with "Ha Hb [$Hu $Ho $Hd $Hstore] (Hnext Hcell)").
    - rewrite (bool_decide_true (r <> NULL_loc)); last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      traceback_jump.
      iApply (wps_replace_exception_field _ _ _ _ Trace _ _ _ _ Hr Hd
        (ex_intro _ _ (val_to_of_loc NULL_loc)) with "Hd Hcell").
      iIntros "Hd Hcell".
      iApply (wps_release_value _ _ _ _ _ _ (Φ (i2v 0 i32)) _ Hr Ho
        with "Ho (Hnext Hcell)"). iIntros "Ho Hout".
      by iApply (wps_tb_clear_finish with "Ha Hb [$Hu $Ho $Hd $Hstore] Hout").
  Qed.
End Clear.
