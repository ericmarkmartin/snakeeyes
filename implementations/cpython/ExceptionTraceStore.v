From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields ReferenceTemps ExceptionFieldCell ExceptionSave
  ExceptionTraceFrame ExceptionTraceReturn.

Local Open Scope string_scope.

Section Store.
  Context `{!refinedcG Σ}.

  (* For a traceback Py_XSETREF evaluates the retaining expression
     between saving the old pointer and publishing the replacement. *)
  Definition tb_store e p q (Q : iProp Σ) :=
    (∃ raw, exception_cell p Trace raw ∗
      WP call_ptr (tb_new e) q {{ v, ⌜v = val_of_loc q⌝ ∗
        (exception_cell p Trace v -∗ WP Call (Val (tb_xdec e)) [Val raw] {{ _, Q }}) }})%I.

  Lemma wps_tb_store e f p q (Φ : val -> iProp Σ) :
    has_layout_loc (tb_self f) void* -> has_layout_loc (tb_arg f) void* ->
    tb_self f ↦ val_of_loc p -∗ tb_arg f ↦ val_of_loc q -∗ tb_scratch f -∗
    tb_store e p q (Φ (i2v 0 i32)) -∗
    WPs Goto "#3" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb (Hu & Hclear & Ho & Hd) (%raw & Hcell & Hnew)".
    iAssert (⌜is_Some (val_to_loc raw)⌝)%I as %[r Hr].
    { by iDestruct "Hcell" as "(_ & _ & $ & _)". }
    traceback_jump. traceback_jump.
    iApply (wps_save_exception_field _ _ _ _ Trace _ _ _ _ Ha with "Ha Hd Ho Hcell").
    iIntros (Ho Hd) "Ha Hd Ho Hcell".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hnew"). iIntros (v) "[-> Hnext]".
    iApply (wps_replace_exception_field _ _ _ _ Trace _ _ _ _ Hr Hd
      (ex_intro _ _ (val_to_of_loc q)) with "Hd Hcell").
    iIntros "Hd Hcell".
    iApply (wps_release_value _ _ _ _ _ _ (Φ (i2v 0 i32)) _ Hr Ho
      with "Ho (Hnext Hcell)"). iIntros "Ho Hout".
    traceback_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done. traceback_jump.
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    by iApply (wps_tb_success with "Ha Hb [$Hu $Hclear $Ho $Hd] Hout").
  Qed.
End Store.
