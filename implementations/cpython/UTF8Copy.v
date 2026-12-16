From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack CString Branch Unary.
From SnakeEyes.CPython Require Import UTF8Frame UTF8Allocation.

Local Open Scope Z_scope.

Definition ascii_expr e f :=
  Call (Val (uw_ascii e)) [
    (use{PtrOp} (Val (uf_s f)))%E; (use{PtrOp} (Val (uf_end f)))%E;
    UnOp (CastOp PtrOp) PtrOp (Call (Val (uw_data e))
      [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val (uf_u f)))%E])].

Definition ascii_call e (p : loc) n (dest : val) :=
  Call (Val (uw_ascii e)) [Val p; Val (p +ₗ n); Val dest].

Section Scan.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ Q : val -> iProp Σ).

  (* The two dependency calls expose the same data pointer. The cast to
     Py_UCS1 * is verified between them. *)
  Definition ascii_calls e p n u Q :=
    (WP call_ptr (uw_data e) u {{ d, ⌜is_Some (val_to_loc d)⌝ ∗
      WP ascii_call e p n d {{ Q }} }})%I.

  Lemma wp_ascii_expr e f p n u Q Φ :
    uf_layout f ->
    uf_s f ↦ val_of_loc p -∗ uf_storage f p n u -∗ ascii_calls e p n u Q -∗
    (∀ v, uf_s f ↦ val_of_loc p -∗ uf_storage f p n u -∗ Q v -∗ Φ v) -∗
    WP ascii_expr e f {{ Φ }}.
  Proof.
    iIntros ([Hs _]) "Hs (%Hl & Hbase & Hend & Hu) Hrun Hnext".
    destruct Hl as (Hbase & Hend & Hu). rewrite /ascii_expr.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_ptr_local _ _ _ Hend with "Hend"). iIntros "Hend".
    iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Hu with "Hu"). iIntros "Hu".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hcopy]". destruct Hv as [dest Hv].
    iApply (wp_cast_loc _ _ dest); first done. iNext.
    iApply (wp_wand with "Hcopy"). iIntros (k) "Hk".
    by iApply ("Hnext" with "Hs [$Hbase $Hend $Hu] Hk").
  Qed.

  Lemma buffer_alive p data i :
    data ≠ [] -> byte_buffer p data -∗ alloc_alive_loc (p +ₗ i).
  Proof.
    iIntros (Hne) "(%bs & %Hbs & Hp)". destruct Hbs as [_ <-].
    iApply (alloc_alive_loc_mono p); first done.
    iApply (heap_mapsto_alive with "Hp"). by destruct bs.
  Qed.

  (* A one-past-end cursor is legal for equality, including when it
     points immediately before a different allocation. Use the original
     input bytes to witness liveness of both pointers. *)
  Lemma wp_buffer_at_end p data k Φ :
    data ≠ [] -> 0 ≤ k ≤ character_count data ->
    byte_buffer p data -∗
    (byte_buffer p data -∗
      Φ (i2v (bool_to_Z (bool_decide (k = character_count data))) i32)) -∗
    WP BinOp (EqOp i32) PtrOp PtrOp (Val (p +ₗ k))
      (Val (p +ₗ character_count data)) {{ Φ }}.
  Proof.
    iIntros (Hne Hk) "Hp Hnext".
    iDestruct (buffer_cursor _ _ _ Hk with "Hp") as "#Hcur".
    iDestruct (buffer_limit with "Hp") as "#Hend".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (k = character_count data)) i32
      with "Hcur Hend"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - simpl. do 2 f_equal. by apply bool_decide_ext, Z.add_cancel_l.
    - iSplit; first by iApply (buffer_alive _ _ _ Hne with "Hp").
      iSplit; first by iApply (buffer_alive _ _ _ Hne with "Hp").
      iNext. by iApply "Hnext".
  Qed.
End Scan.
