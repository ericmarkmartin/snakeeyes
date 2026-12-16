From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack Branch WideText.
From SnakeEyes.CPython Require Import ReserveCells UCS4Room UCS4Widen FromWideLoad.

Local Open Scope Z_scope.

Section Limit.
  Context `{!refinedcG Σ}.

  (* A counted input may end exactly one past the allocation. Keep a
     fractional loan of the original nonempty range while iterating. *)
  Definition fw_live (P : iProp Σ) p := P ⊢ alloc_alive_loc p.

  Lemma fw_live_start p q s :
    s ≠ [] -> fw_live (p ↦{q} units Wide s)%I p.
  Proof.
    intros Hne. rewrite /fw_live. iApply heap_mapsto_alive.
    rewrite units_length. destruct s; [done|discriminate].
  Qed.

  Lemma fw_live_next P p i : fw_live P p -> fw_live P (ucs_advance p i).
  Proof.
    rewrite /fw_live. intros Hl. iIntros "HP". iApply (alloc_alive_loc_mono p); first done.
    by iApply Hl.
  Qed.

  Lemma wp_fw_less a b p n (P : iProp Σ) (Φ : val -> iProp Σ) :
    fw_live P p -> loc_in_bounds p 0 -∗ loc_in_bounds (ucs_advance p n) 0 -∗
    P -∗ pointer_word a p -∗ pointer_word b (ucs_advance p n) -∗
    (P -∗ pointer_word a p -∗ pointer_word b (ucs_advance p n) -∗
      Φ (i2v (bool_to_Z (bool_decide (0 < n)%nat)) i32)) -∗
    WP BinOp (LtOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (use{PtrOp} (Val b))%E {{ Φ }}.
  Proof.
    iIntros (Hlive) "#Hb #He HP Ha Hlimit Hnext".
    iApply wp_left_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (read_cursor with "Hlimit"). iIntros "Hlimit".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (0 < n)%nat) i32
      with "Hb He"); [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - rewrite /ucs_advance /= bool_decide_true; last done.
      do 2 f_equal. apply bool_decide_ext. unfold addr. lia.
    - iSplit; first by iApply Hlive.
      iSplit; first by iApply (fw_live_next _ _ n Hlive).
      iNext. by iApply ("Hnext" with "HP Ha Hlimit").
  Qed.
End Limit.
