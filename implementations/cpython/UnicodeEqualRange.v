From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells Probe SequenceCheck UCS4Widen ASCIIMask
  ASCIIPrefix UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition ue_range bs (i : nat) :=
  (0 < length bs ∧ i ≤ length bs)%nat ∧ scan_size bs ∈ i64.
Definition ue_at (q : loc) (i : nat) := q +ₗ Z.of_nat i.
Definition ue_rest bs (i : nat) := drop i (byte_val <$> bs).
Definition ue_test_end (a b : loc) :=
  BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a))%E (use{PtrOp} (Val b))%E.
Definition ue_distance (a b : loc) :=
  ((use{PtrOp} (Val b)) sub_ptr{it_layout u8, PtrOp, PtrOp} (use{PtrOp} (Val a)))%E.

Lemma ue_rest_length bs i :
  character_count (ue_rest bs i) = Z.of_nat (length bs - i).
Proof. by rewrite /character_count /ue_rest length_drop length_fmap. Qed.

Section Range.
  Context `{!refinedcG Σ}.

  (* Retain the full nonempty allocation while scanning. In particular
     an exhausted suffix still supplies liveness for the end pointer. *)
  Definition ue_range_cells a b q β bs i j :=
    (pointer_word a (ue_at q i) ∗ pointer_word b (ue_at q j) ∗ q ↦{β} scan_bytes bs)%I.

  Definition ue_span a b q β bs i := ue_range_cells a b q β bs i (length bs).

  Lemma ue_bounds q β bs i :
    (i ≤ length bs)%nat -> q ↦{β} scan_bytes bs -∗ loc_in_bounds (ue_at q i) 0.
  Proof.
    iIntros (Hi) "Hdata". iDestruct (heap_mapsto_loc_in_bounds with "Hdata") as "#Hsrc".
    iApply (loc_in_bounds_offset with "Hsrc"); first done.
    all: rewrite /ue_at /scan_bytes ?length_fmap /=; unfold addr; lia.
  Qed.

  Lemma ue_alive q β bs i :
    (0 < length bs)%nat -> q ↦{β} scan_bytes bs -∗ alloc_alive_loc (ue_at q i).
  Proof.
    iIntros (Hn) "Hdata". iApply (alloc_alive_loc_mono q); first done.
    iApply (heap_mapsto_alive with "Hdata"). rewrite /scan_bytes length_fmap. lia.
  Qed.

  Lemma wp_ue_end_test a b q β bs i j (Φ : val -> iProp Σ) :
    (0 < length bs)%nat -> (i ≤ length bs)%nat -> (j ≤ length bs)%nat ->
    ue_range_cells a b q β bs i j -∗
    (ue_range_cells a b q β bs i j -∗ Φ (i2v (bool_to_Z (bool_decide (i = j))) i32)) -∗
    WP ue_test_end a b {{ Φ }}.
  Proof.
    iIntros (Hn Hi Hj) "(Ha & Hb & Hdata) Hnext".
    iDestruct (ue_bounds _ _ _ _ Hi with "Hdata") as "#Hi".
    iDestruct (ue_bounds _ _ _ _ Hj with "Hdata") as "#Hj".
    rewrite /ue_test_end. iApply wp_left_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop _ _ _ _ _ _ _ (bool_decide (i = j)) i32 with "Hi Hj");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool| |].
    - simpl. do 2 f_equal. apply bool_decide_ext. unfold addr. lia.
    - iSplit; first by iApply (ue_alive with "Hdata").
      iSplit; first by iApply (ue_alive with "Hdata").
      iNext. by iApply ("Hnext" with "[$Ha $Hb $Hdata]").
  Qed.

  Lemma ue_end_test a b q β bs i j :
    (0 < length bs)%nat -> (i ≤ length bs)%nat -> (j ≤ length bs)%nat ->
    ⊢ reads_flag (ue_range_cells a b q β bs i j) (ue_test_end a b) (bool_decide (i = j)).
  Proof.
    intros Hn Hi Hj. iIntros "!>" (Φ) "H Hnext".
    iApply (wp_ue_end_test _ _ _ _ _ _ _ _ Hn Hi Hj with "H").
    iIntros "H". iApply ("Hnext" with "[] H"). by rewrite i2v_bool_Some.
  Qed.

  Lemma ue_ptr_diff a b q β bs i :
    ue_range bs i ->
    ⊢ uj_value (ue_span a b q β bs i) (ue_distance a b)
      ptrdiff_t (character_count (ue_rest bs i)).
  Proof.
    intros [[Hn Hi] Hsize]. iIntros "!>" (Φ) "(Ha & Hb & Hdata) Hnext".
    iDestruct (ue_bounds _ _ _ _ Hi with "Hdata") as "#Hi".
    iDestruct (ue_bounds _ _ _ _ (Nat.le_refl (length bs)) with "Hdata") as "#Hj".
    rewrite ue_rest_length. have Hfit : Z.of_nat (length bs - i) ∈ ptrdiff_t.
    { change (-2^63 ≤ Z.of_nat (length bs) ≤ 2^63 - 1) in Hsize.
      change (-2^63 ≤ Z.of_nat (length bs - i) ≤ 2^63 - 1). lia. }
    rewrite /ue_distance. iApply wp_left_operand. iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (read_cursor with "Ha"). iIntros "Ha".
    destruct (val_of_Z_is_Some None _ _ Hfit) as [v Hv].
    iApply (wp_ptr_diff _ _ _ _ _ _ v with "Hj Hi");
      [apply val_to_of_loc|apply val_to_of_loc| |done|done|].
    - change (val_of_Z ((q.2 + Z.of_nat (length bs) - (q.2 + Z.of_nat i)) / 1)
        ptrdiff_t None = Some v).
      rewrite Z.div_1_r. by replace (q.2 + Z.of_nat (length bs) - (q.2 + Z.of_nat i))
        with (Z.of_nat (length bs - i)) by lia.
    - iSplit; first by iApply (ue_alive with "Hdata").
      iNext. iApply ("Hnext" with "[] [$Ha $Hb $Hdata]"). iPureIntro. by eapply val_to_of_Z.
  Qed.
End Range.
