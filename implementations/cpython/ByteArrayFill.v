From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary Branch IntBranch BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload
  ByteArrayView ByteArrayGetFrame ByteArrayExports.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition array_fill_call e (a b c d : loc) :=
  (Call (ba_fill e) [@{expr} use{PtrOp} (Val b);
    UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)); use{PtrOp} (Val d);
    size_call_expr (ba_size e) a; i2v 0 i32; use{IntOp i32} (Val c)])%E.

Section Fill.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P : iProp Σ).

  (* The macro reads the length once for the data pointer. FillInfo's
     length argument reads the same field a second time. *)
  Lemma wp_array_fill e a b c d h p v k flags n P Φ :
    has_layout_loc c (it_layout i32) -> int_value v flags ->
    reads_size P (call_ptr (ba_size e) h) n -∗ P -∗
    pointer_word a h -∗ pointer_word b p -∗ c ↦ v -∗ pointer_word d k -∗
    (∀ len, ⌜val_to_Z len i64 = Some n⌝ -∗ P -∗
      pointer_word a h -∗ b ↦|void*| -∗ c ↦|it_layout i32| -∗ d ↦|void*| -∗
      WP fill_info_call (ba_fill e) (p,h,k,len,i2v 0 i32,v) {{ Φ }}) -∗
    WP array_fill_call e a b c d {{ Φ }}.
  Proof.
    iIntros (Hc Hv) "#Hsize HP [%Ha Ha] [%Hb Hb] Hc [%Hd Hd] Hnext".
    rewrite /array_fill_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iPoseProof (read_local a h Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iPoseProof (read_size_call a h _ _ _ Ha with "Hsize") as "#Hlen".
    iApply ("Hlen" with "[$Ha $HP]"). iIntros (len Hlen) "[Ha HP]".
    iApply @wp_value. iApply (wp_int_local _ _ _ _ _ Hc Hv with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_int _ _ _ _ Hc Hv with "Hc") as "Hc".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    by iApply ("Hnext" with "[] HP [$Ha] Hb Hc Hd").
  Qed.

  (* Only a nonnegative result causes an export. In particular, a
     failing diagnostic does not need to preserve a pre-call count. *)
  Definition array_fill_result h Φ v :=
    (∃ status, ⌜val_to_Z v i32 = Some status⌝ ∗
      if decide (status < 0) then Φ (i2v (-1) i32) else
      ∃ old, ⌜0 ≤ old < max_int i64⌝ ∗ array_exports h old ∗
        (array_exports h (old + 1) -∗ Φ (i2v 0 i32)))%I.

  Lemma wp_array_fill_result e a b c d h v Φ :
    pointer_word a h -∗ b ↦|void*| -∗ c ↦|it_layout i32| -∗ d ↦|void*| -∗
    array_fill_result h Φ v -∗
    WP ((Val v) <{IntOp i32,IntOp i32,i32} (i2v 0 i32))%E {{ u,
      WPs (if{IntOp i32,Some "#2"}: (Val u) then Goto "#3" else Goto "#4")
        {{ array_get_blocks e a b c d, array_get_post a b c d Φ }} }}.
  Proof.
    iIntros "Ha Hb Hc Hd (%status & %Hv & Hnext)".
    iApply (wp_int_lt _ _ _ status 0); [done|done|]. iNext.
    destruct (decide (status < 0)) as [Hneg|Hok].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      bytearray_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. iPoseProof (forget_word with "Ha") as "Ha". by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      bytearray_jump. bytearray_jump. iDestruct "Hnext" as (old Hold) "[Hcount Hnext]".
      have Hinc : old + 1 ∈ i64 by split; [change (-2^63 ≤ old + 1)|]; lia.
      iApply (wps_array_exports a h old (old + 1) with "Ha Hcount"); try done.
      iIntros "Ha Hcount". iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha". iFrame. by iApply "Hnext".
  Qed.
End Fill.
