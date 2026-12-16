From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ternary StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen TruthOps
  Thread BytesViewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_bad_output e :=
  Call (Val (bv_bad e)) [Val (bv_file e); Val (i2v 1268 i32)].

Section Required.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_bytes_failed a b c p s len blocks Φ :
    pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
    Φ (i2v (-1) i32) -∗
    WPs Return (UnOp NegOp (IntOp i32) (i2v 1 i32)) {{ blocks, bytes_status_post a b c Φ }}.
  Proof.
    iIntros "Ha Hb Hc Hout". wps_bind.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. by iApply (bytes_status_done with "Ha Hb Hc Hout").
  Qed.

  (* The missing-output error takes precedence over the type check.
     Neither the receiver nor the optional size cell is dereferenced. *)
  Theorem wp_bytes_missing e api p len Φ :
    fntbl_entry api (bytes_status_body e) -∗
    WP bytes_bad_output e {{ _, Φ (i2v (-1) i32) }} -∗
    WP call_three api p (val_of_loc NULL_loc) len {{ Φ }}.
  Proof.
    iIntros "Hfn Hfail".
    iApply (wp_bytes_status_frame with "Hfn"). iIntros (a b c) "Ha Hb Hc".
    bytes_view_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_view_jump. wps_bind.
    iApply (wp_wand with "Hfail"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply (wps_bytes_failed with "Ha Hb Hc Hout").
  Qed.

  Lemma wp_bytes_required e api p s len old Φ :
    fntbl_entry api (bytes_status_body e) -∗ pointer_out s (Some old) None -∗
    (∀ a b c, pointer_word a p -∗ pointer_word b s -∗ pointer_word c len -∗
      pointer_out s (Some old) None -∗
      WPs Goto "#1" {{ bytes_status_blocks e a b c, bytes_status_post a b c Φ }}) -∗
    WP call_three api p (val_of_loc s) len {{ Φ }}.
  Proof.
    iIntros "Hfn [%Hlayout Hslot] Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hslot") as "#Hbnd".
    iApply (wp_bytes_status_frame with "Hfn"). iIntros (a b c) "Ha Hb Hc".
    bytes_view_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_test_nonnull with "Hbnd"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    bytes_view_jump. by iApply ("Hnext" with "Ha Hb Hc [$Hslot]").
  Qed.
End Required.
