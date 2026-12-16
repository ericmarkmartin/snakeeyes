From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Forward Branch IntBranch.
From SnakeEyes.CPython Require Import ArgumentFrame UnicodeCharCode CharFrame UnicodeSized
  TruthOps GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ordinal_env := OrdinalEnv {
  ord_error : loc; ord_message : loc; ord_set : loc; ord_char : loc
}.

Definition ordinal_body e :=
  impl_PyUnicode_FromOrdinal (ord_error e) (ord_message e) (ord_set e) (ord_char e).
Definition ordinal_failure e := text_set (ord_set e) (ord_error e) (ord_message e).

Definition ordinal_test (a : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32
    (BinOp (LtOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val a))%E (i2v 0 i32))
    (BinOp (GtOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val a))%E (i2v 1114111 i32)).

Section Ordinal.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_ordinal_test a v n Φ :
    has_layout_loc a (it_layout i32) -> val_to_Z v i32 = Some n ->
    a ↦ v -∗ (a ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (¬ 0 ≤ n ≤ 1114111))) i32)) -∗
    WP ordinal_test a {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha Hnext".
    rewrite /ordinal_test /LogicalOr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n < 0)).
    - rewrite !bool_decide_true; try lia.
      iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply "Hnext".
    - rewrite (bool_decide_false (n < 0)); last done.
      iApply (wp_if_int _ _ _ _ _ 0); first done. wp_bind.
      iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". wp_bind.
      iApply (wp_int_gt _ _ _ n 1114111); [done|done|]. iNext.
      destruct (decide (n > 1114111)).
      + rewrite !bool_decide_true; try lia.
        iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value. by iApply "Hnext".
      + rewrite !bool_decide_false; try lia.
        iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. by iApply "Hnext".
  Qed.

  Definition ordinal_route e n Φ :=
    (if decide (0 ≤ n ≤ 1114111) then
       ∀ v, ⌜val_to_Z v u32 = Some n⌝ -∗ WP Call (Val (ord_char e)) [Val v] {{ Φ }}
     else WP ordinal_failure e {{ _, Φ (val_of_loc NULL_loc) }})%I.

  Theorem wp_PyUnicode_FromOrdinal e api v n Φ :
    val_to_Z v i32 = Some n ->
    fntbl_entry api (ordinal_body e) -∗ ordinal_route e n Φ -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hrun".
    iApply (wp_argument_frame [("ordinal", IntOp i32)] _ api [v] with "Hfn");
      [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "[Ha _]".
    char_jump. wps_bind. iApply (wp_ordinal_test _ _ _ _ Harg Hv with "Ha"). iIntros "Ha".
    rewrite /ordinal_route. destruct (decide (0 ≤ n ≤ 1114111)).
    - rewrite bool_decide_false; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. char_jump. char_jump. wps_bind.
      iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Harg Hv with "Ha"). iIntros "Ha".
      iApply (wp_integer_cast _ _ _ _ _ Hv); first by change (0 ≤ n ≤ 4294967295); lia.
      iIntros (x Hx). iApply (wp_wand with "(Hrun [//])").
      iIntros (r) "HΦ". iApply wps_return. by iFrame.
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. char_jump. wps_bind.
      rewrite /AddrOf. iApply (wp_wand with "Hrun"). iIntros (r) "HΦ".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return. by iFrame.
  Qed.
End Ordinal.
