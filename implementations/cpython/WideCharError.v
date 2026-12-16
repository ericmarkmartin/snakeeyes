From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import DiagnosticCall WideCharFrame WideCharCall WideCharCheck.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition wa_line (alloc : bool) := if alloc then 3278 else 3236.
Definition wa_error e alloc (missing : bool) :=
  if missing then internal_error (wc_bad e) (wc_file e) (i2v (wa_line alloc) i32)
  else Call (Val (wc_wrong e)) [].
Definition wa_sentinel (alloc : bool) :=
  if alloc then val_of_loc NULL_loc else i2v (-1) i64.
Definition wa_return (alloc : bool) :=
  if alloc then Val NULL_loc
  else UnOp (CastOp (IntOp i64)) (IntOp i32) (UnOp NegOp (IntOp i32) (i2v 1 i32)).

Section Error.
  Context `{!refinedcG Σ}.

  Lemma wps_wa_error e f alloc (missing : bool) h p cap Φ :
    wa_args f alloc h p cap -∗ WP wa_error e alloc missing {{ _, Φ (wa_sentinel alloc) }} -∗
    WPs Goto (if missing then wa_missing alloc else wa_reject alloc)
      {{ wa_blocks e f alloc, wa_post f alloc Φ }}.
  Proof.
    iIntros "Hargs Hnext".
    iApply (wps_goto _ _ _ (expr: wa_error e alloc missing; Return (wa_return alloc))%E);
      first by destruct alloc, missing.
    iNext. wps_bind. iApply (wp_wand with "Hnext"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    destruct alloc.
    - iApply wps_return. by iApply (wa_forget with "Hargs HΦ").
    - rewrite /wa_return. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
      iApply wps_return. by iApply (wa_forget with "Hargs HΦ").
  Qed.
End Error.
