From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields CFunctionClass GCAllocCode GCLinkControls.

Local Open Scope string_scope.

Record schedule_env := ScheduleEnv {
  load_collecting : loc;
  pending_error : loc;
  schedule_gc : loc;
}.

Definition busy_flag state := state at{struct__gc_runtime_state}ₗ "collecting".

Definition idle_expr e (a : loc) :=
  (BinOp (EqOp i32) (IntOp i32) (IntOp i32) (i2v 0 i32)
    (Call (Val (load_collecting e)) [@{expr}
      &((!{PtrOp} (Val a)) at{struct__gc_runtime_state} "collecting")]))%E.

Definition clear_expr e (b : loc) :=
  (BinOp (EqOp i32) PtrOp PtrOp (UnOp (CastOp PtrOp) (IntOp i32) (i2v 0 i32))
    (Call (Val (pending_error e)) [@{expr} use{PtrOp} (Val b)]))%E.

Definition decision_expr e a b :=
  (((active_expr a) &&{IntOp i32,IntOp i32,i32} (idle_expr e a))
   &&{IntOp i32,IntOp i32,i32} (clear_expr e b))%E.

Section Scheduling.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition schedule_result e t P (schedule : bool) : iProp Σ :=
    if schedule then (WP call_ptr (schedule_gc e) t {{ _, P }})%I else P.

  Definition exception_probe e t P : iProp Σ :=
    (WP call_ptr (pending_error e) t {{ r, ∃ target, ⌜r = val_of_loc target⌝ ∗
      wp_if_precond target ∗ schedule_result e t P (bool_decide (target = NULL_loc)) }})%I.

  (* The atomic helper is called only after all three ordinary tests
     pass. A nonzero collecting flag also suppresses the exception read. *)
  Definition scheduler_service e state t P (active : bool) : iProp Σ :=
    if active then
      (WP call_ptr (load_collecting e) (busy_flag state) {{ v, ∃ busy,
        ⌜val_to_Z v i32 = Some busy⌝ ∗
        if bool_decide (0 = busy) then exception_probe e t P else P }})%I
    else P.

  Lemma wp_idle e a state t P (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> loc_in_bounds state (ly_size struct__gc_runtime_state) -∗
    a ↦ val_of_loc state -∗ scheduler_service e state t P true -∗
    (∀ b : bool, a ↦ val_of_loc state -∗ (if b then exception_probe e t P else P) -∗
      Φ (i2v (bool_to_Z b) i32)) -∗ WP idle_expr e a {{ Φ }}.
  Proof.
    iIntros (Ha) "#Hb Ha Hload Hnext". rewrite /idle_expr.
    iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    rewrite /AddrOf. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ _ struct__gc_runtime_state "collecting" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_wand with "Hload"). iIntros (v) "Hresult". iDestruct "Hresult" as (busy Hv) "Hresult".
    iApply (wp_int_eq _ _ _ 0 busy); [done|done|]. iNext.
    by iApply ("Hnext" $! (bool_decide (0 = busy)) with "Ha Hresult").
  Qed.

  Lemma wp_clear e b t P (Φ : val -> iProp Σ) :
    has_layout_loc b void* -> b ↦ val_of_loc t -∗ exception_probe e t P -∗
    (∀ ok, b ↦ val_of_loc t -∗ schedule_result e t P ok -∗
      Φ (i2v (bool_to_Z ok) i32)) -∗ WP clear_expr e b {{ Φ }}.
  Proof.
    iIntros (Hb) "Hb Hprobe Hnext". rewrite /clear_expr.
    iApply wp_left_operand. iApply wp_cast_int_null; first done. iNext.
    iApply wp_right_operand. iApply (wp_call_pointer _ _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "Hprobe"). iIntros (v) "Hresult".
    iDestruct "Hresult" as (target ->) "[Hvalid Hresult]".
    iApply (wp_null_left with "Hvalid").
    by iApply ("Hnext" $! (bool_decide (target = NULL_loc)) with "Hb Hresult").
  Qed.

  Lemma wp_and_true right (Φ : val -> iProp Σ) :
    WP right {{ v, WP IfE (IntOp i32) (Val v) (i2v 1 i32) (i2v 0 i32) {{ Φ }} }} -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val (i2v 1 i32)) right {{ Φ }}.
  Proof.
    iIntros "Hread". rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 1); first done.
    wp_bind. done.
  Qed.

  Lemma wp_and_false right (Φ : val -> iProp Σ) :
    Φ (i2v 0 i32) -∗
    WP LogicalAnd (IntOp i32) (IntOp i32) i32 (Val (i2v 0 i32)) right {{ Φ }}.
  Proof.
    iIntros "H". rewrite /LogicalAnd. iApply (wp_if_int _ _ _ _ _ 0); first done.
    by iApply @wp_value.
  Qed.

  Theorem wp_decision e a b state t n threshold enabled P (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc state -∗ b ↦ val_of_loc t -∗ gc_controls state n threshold enabled -∗
    scheduler_service e state t P (check_collection n threshold enabled) -∗
    (∀ yes, a ↦ val_of_loc state -∗ b ↦ val_of_loc t -∗ gc_controls state n threshold enabled -∗
      schedule_result e t P yes -∗ Φ (i2v (bool_to_Z yes) i32)) -∗
    WP decision_expr e a b {{ Φ }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb Hctrl Hsched Hnext".
    iAssert (loc_in_bounds state (ly_size struct__gc_runtime_state)) as "#Hbound";
      first by iDestruct "Hctrl" as "[$ _]".
    rewrite /decision_expr. iApply wp_and_left. iApply wp_and_left.
    iApply (wp_active _ _ _ _ _ _ Ha with "Ha Hctrl"). iIntros "Ha Hctrl".
    destruct (check_collection n threshold enabled).
    - iApply wp_and_true. iApply (wp_idle _ _ _ _ _ _ Ha with "Hbound Ha Hsched").
      iIntros (idle) "Ha Hprobe". destruct idle.
      + iApply (wp_if_int _ _ _ _ _ 1); first done. iApply @wp_value.
        iApply wp_and_true. iApply (wp_clear _ _ _ _ _ Hb with "Hb Hprobe").
        iIntros (ok) "Hb Hfinish". iApply (wp_if_int _ _ _ _ _ (bool_to_Z ok)); first by destruct ok.
        destruct ok; iApply @wp_value; by iApply ("Hnext" with "Ha Hb Hctrl Hfinish").
      + iApply (wp_if_int _ _ _ _ _ 0); first done. iApply @wp_value. iApply wp_and_false.
        by iApply ("Hnext" $! false with "Ha Hb Hctrl Hprobe").
    - iApply wp_and_false. iApply wp_and_false.
      by iApply ("Hnext" $! false with "Ha Hb Hctrl Hsched").
  Qed.
End Scheduling.
