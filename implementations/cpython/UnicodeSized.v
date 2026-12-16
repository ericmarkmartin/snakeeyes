From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Forward Branch IntBranch Binary Indexed.
From SnakeEyes.CPython Require Import ArgumentFrame UnicodeFromCode UnicodeDecode
  Fields DiagnosticCall ReferenceWrappers GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record unicode_size_env := UnicodeSizeEnv {
  us_system : loc; us_negative : loc; us_null : loc; us_set : loc;
  us_decode : loc; us_empty : loc
}.

Definition sized_body e :=
  impl_PyUnicode_FromStringAndSize (us_system e) (us_negative e) (us_null e)
    (us_set e) (us_decode e) (us_empty e).

Definition text_set (api cell message : loc) :=
  Call (Val api) [(use{PtrOp} (Val cell))%E; Val message].

Section Size.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_text_set api cell message cls Φ :
    error_symbol cell cls -∗
    (error_symbol cell cls -∗ WP call_pair api cls message {{ Φ }}) -∗
    WP text_set api cell message {{ Φ }}.
  Proof.
    iIntros "Hsym Hnext". rewrite /text_set.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_error_symbol cell cls) as "#Hread".
    iApply ("Hread" with "Hsym"). iIntros "Hsym". iApply @wp_value. by iApply "Hnext".
  Qed.

  Definition sized_route e p iv (n : Z) Φ :=
    (if decide (n < 0) then
       WP text_set (us_set e) (us_system e) (us_negative e) {{ _, Φ (val_of_loc NULL_loc) }}
     else wp_if_precond p ∗
       if decide (p ≠ NULL_loc) then WP stateful_call (us_decode e) p iv NULL_loc NULL_loc {{ Φ }}
       else if decide (n > 0) then
         WP text_set (us_set e) (us_system e) (us_null e) {{ _, Φ (val_of_loc NULL_loc) }}
       else WP Call (Val (us_empty e)) [] {{ Φ }})%I.

  Local Ltac text_jump :=
    iApply wps_goto; [done|];
    iNext; rewrite /subst_stmt /subst_l /subst /=.

  Local Ltac text_fail :=
    text_jump; wps_bind; rewrite /AddrOf;
    iApply (wp_wand with "Hrun"); iIntros (u) "Hout";
    iApply wps_exprs; iApply step_fupd_intro; [done|];
    iNext; iApply wps_return; by iFrame.

  (* The size check precedes the NULL check. Only (NULL, 0) goes to
     unicode_get_empty directly. A non-NULL zero-sized buffer reaches
     the stateful decoder with both optional arguments NULL. *)
  Theorem wp_PyUnicode_FromStringAndSize e api p iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (sized_body e) -∗ sized_route e p iv n Φ -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hrun".
    iApply (wp_argument_frame [("u", PtrOp); ("size", IntOp i64)]
      _ api [val_of_loc p; iv] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hb & _)". text_jump.
    wps_bind. iApply wp_left_operand. iApply (wp_int_local with "Hb"); [done|exact Hi|].
    iIntros "Hb". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
    rewrite /sized_route. destruct (decide (n < 0)) as [Hneg|Hok].
    { rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      text_fail. }
    rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    text_jump. text_jump. iDestruct "Hrun" as "[Htest Hrun]".
    wps_bind. iApply wp_left_operand. iApply (wp_ptr_local with "Ha"); first done.
    iIntros "Ha". iApply (wp_reference_test with "Htest"); first apply val_to_of_loc.
    destruct (decide (p ≠ NULL_loc)) as [Hnz|Hnull].
    { rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      text_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Ha"); first done. iIntros "Ha".
      iApply (wp_int_local with "Hb"); [done|exact Hi|]. iIntros "Hb".
      iApply @wp_value. iApply @wp_value. iApply (wp_wand with "Hrun").
      iIntros (v) "Hout". iApply wps_return. by iFrame. }
    rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    text_jump. text_jump.
    wps_bind. iApply wp_left_operand. iApply (wp_int_local with "Hb"); [done|exact Hi|].
    iIntros "Hb". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n > 0)) as [Hpos|Hempty].
    { rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      text_fail. }
    rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    text_jump. text_jump. wps_bind. iApply (wp_wand with "Hrun").
    iIntros (v) "Hout". iApply wps_return. by iFrame.
  Qed.
End Size.
