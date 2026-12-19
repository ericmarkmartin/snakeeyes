From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ExceptionFields.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import Fields ExceptionFieldsCode ExceptionTraceFrame.

Local Open Scope string_scope.

Definition tb_message e why :=
  match why with DeleteTrace => tb_delete e | WrongTraceType => tb_expected e end.

Definition tb_report_block why :=
  match why with DeleteTrace => "#15" | WrongTraceType => "#14" end.

Definition tb_failure e why :=
  (expr: Call (Val (tb_report e)) [@{expr} use{PtrOp} (Val (tb_type_error e));
     AddrOf (Val (tb_message e why))];
   Return (UnOp NegOp (IntOp i32) (i2v 1 i32)))%E.

Section Return.
  Context `{!refinedcG Σ}.

  Lemma wps_tb_success e f (Φ : val -> iProp Σ) :
    tb_self f ↦|void*| -∗ tb_arg f ↦|void*| -∗ tb_scratch f -∗ Φ (i2v 0 i32) -∗
    WPs Goto "#2" {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros "Ha Hb Hscratch Hout". traceback_jump. iApply wps_return. by iFrame.
  Qed.

  (* The two errors use different static literals. The caller owns
     their contents, and supplies the error-setting operation. *)
  Definition tb_reject e why (Q : iProp Σ) :=
    (∃ exc β, ⌜has_layout_loc (tb_type_error e) void*⌝ ∗
      tb_type_error e ↦{β} val_of_loc exc ∗
      (tb_type_error e ↦{β} val_of_loc exc -∗
        WP call_pair (tb_report e) exc (tb_message e why) {{ _, Q }}))%I.

  Lemma wps_tb_reject e f why (Φ : val -> iProp Σ) :
    tb_self f ↦|void*| -∗ tb_arg f ↦|void*| -∗ tb_scratch f -∗
    tb_reject e why (Φ (i2v (-1) i32)) -∗
    WPs Goto (tb_report_block why) {{ tb_blocks e f, tb_post f Φ }}.
  Proof.
    iIntros "Ha Hb Hscratch (%exc & %β & %Ht & Ht & Hreport)".
    iApply (wps_goto _ _ _ (tb_failure e why)); first by destruct why.
    iNext. rewrite /tb_failure. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Ht"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Ht". rewrite mem_cast_id_loc /AddrOf. iApply @wp_value.
    iApply (wp_wand with "(Hreport Ht)"). iIntros (r) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. by iFrame.
  Qed.
End Return.
