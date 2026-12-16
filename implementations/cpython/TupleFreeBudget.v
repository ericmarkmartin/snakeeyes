From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields Payload GCLinkFields ReserveCells LongWord
  RecursionBudget ShortCircuit Thread ThreadGet TupleFreeCode TupleFreeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition later_address t := t at{struct__ts}ₗ "delete_later".

  Lemma tuple_drop_thread_layout t :
    ly_size struct__ts = 312%nat /\
    t at{struct__ts}ₗ "c_recursion_remaining" = remaining_address t /\
    offset_of (sl_members struct__ts) "delete_later" = Some 168%nat.
  Proof. by repeat split. Qed.

  Lemma current_thread_get api tls t :
    current_entries api tls -∗ loc_in_bounds t 0 -∗
    thread_get (λ _ : unit, λ _ : option unit, thread_cell tls t) api t.
  Proof.
    iIntros "#Hfn #Ht !>" (w err). iIntros "!>" (Φ) "Hcell Hnext".
    iApply (wp_wand with "[Hcell]").
    { by iApply (wp_PyThreadState_Get with "Hfn Ht Hcell"). }
    iIntros (v) "[-> Hcell]". by iApply "Hnext".
  Qed.

  Lemma wps_skip_deposit P e p b rhs join yes no blocks Φ :
    50 < b -> reads_ptr P e p -∗ P -∗ signed_cell p b -∗
    (⌜b ∈ i32⌝ -∗ P -∗ signed_cell p b -∗ WPs no {{ blocks, Φ }}) -∗
    WPs (if{IntOp i32, join}:
      (use{IntOp i32} e ≤{IntOp i32, IntOp i32, i32} (i2v 50 i32)) &&{IntOp i32, IntOp i32, i32} rhs
      then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros (Hb) "#Hfield Ha Hb Hnext".
    wps_bind. iApply wp_and_left. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hfield Ha Hb"). iIntros (u Hu) "Ha Hb".
    have Hrange := val_to_Z_in_range _ _ _ Hu.
    iApply (wp_int_le _ _ _ b 50); [done|done|]. iNext.
    rewrite bool_decide_false; last lia. iApply wp_and_false.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    by iApply ("Hnext" with "[] Ha Hb").
  Qed.

  (* The fast path through Py_TRASHCAN_BEGIN decrements the recursion
     budget while the elements are released. Keep this cell available
     to nested destructors. *)
  Lemma wps_drop_enter e f tls t b Φ :
    50 < b ->
    current_entries (td_get e) tls -∗ loc_in_bounds t (ly_size struct__ts) -∗
    thread_cell tls t -∗ signed_cell (remaining_address t) b -∗
    df_thread f ↦|void*| -∗
    (⌜has_layout_loc (df_thread f) void*⌝ -∗ ⌜b ∈ i32⌝ -∗ df_thread f ↦ val_of_loc t -∗
      thread_cell tls t -∗ signed_cell (remaining_address t) (b - 1) -∗
      WPs (Val (df_index f) <-{IntOp i64} (size_call_expr (td_size e) (df_op f));
        Val (df_index f) <-{IntOp i64}
          (use{IntOp i64} (Val (df_index f))) -{IntOp i64, IntOp i64}
            (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32));
        Goto "#6") {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#3" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros (Hb) "#Hget #Ht Htls Hb Ha Hnext".
    iPoseProof (loc_in_bounds_shorten _ _ 0 with "Ht") as "#Ht0"; first lia.
    iPoseProof (current_thread_get with "Hget Ht0") as "#Hread".
    drop_jump. iApply (wps_get_thread _ _ _ tt None with "Hread Htls Ha").
    iIntros (Ha) "Ha Htls".
    iPoseProof (read_local_member _ _ struct__ts "c_recursion_remaining" Ha ltac:(by eexists)
      with "Ht") as "#Hfield".
    iApply (wps_skip_deposit _ _ _ _ _ _ _ _ _ _ Hb with "Hfield Ha Hb").
    iIntros (Hrange) "Ha Hb".
    have Hdec : b - 1 ∈ i32.
    { change (-2147483648 ≤ b ≤ 2147483647) in Hrange.
      change (-2147483648 ≤ b - 1 ≤ 2147483647). lia. }
    drop_jump. drop_jump.
    iApply (wps_adjust_signed _ _ _ b SubOp (b - 1) with "Hfield Ha Hb"); [done|done|].
    iIntros "Ha Hb". by iApply ("Hnext" with "[] [] Ha Htls Hb").
  Qed.
End Drop.
