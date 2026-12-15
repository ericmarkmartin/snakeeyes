From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferAccess.
From SnakeEyes.CAPI Require Import Branch Stack BufferLayout.
From SnakeEyes.CPython Require Import Probe BufferRequest.

Local Open Scope Z_scope.

Definition contains_mask flags mask := bool_decide (Z.land flags mask = mask).

Lemma single_flag flags bit :
  0 <= bit -> contains_mask flags (2 ^ bit) = Z.testbit flags bit.
Proof.
  intros Hbit. apply eq_true_iff_eq. rewrite /contains_mask bool_decide_eq_true.
  split.
  - intros H. apply (f_equal (λ n, Z.testbit n bit)) in H.
    by rewrite /= Z.land_spec Z.pow2_bits_true // andb_true_r in H.
  - intros H. apply Z.bits_inj. intros i. rewrite Z.land_spec.
    destruct (decide (bit = i)) as [<-|Hne].
    + by rewrite H.
    + by rewrite Z.pow2_bits_false // andb_false_r.
Qed.

Lemma stride_flags flags : contains_mask flags 24 = need_strides flags.
Proof.
  rewrite /need_strides /need_shape -(single_flag flags 3) // -(single_flag flags 4) //.
  change (contains_mask flags 24 = (contains_mask flags 8 && contains_mask flags 16)%bool).
  apply eq_true_iff_eq. rewrite /contains_mask andb_true_iff !bool_decide_eq_true.
  split.
  - intros H. split.
    + apply (f_equal (λ n, Z.land n 8)) in H. by rewrite /= -Z.land_assoc in H.
    + apply (f_equal (λ n, Z.land n 16)) in H. by rewrite /= -Z.land_assoc in H.
  - intros [Ha Hb]. change (Z.land flags (Z.lor 8 16) = 24).
    by rewrite Z.land_lor_distr_r Ha Hb.
Qed.

Definition stride_mask := BinOp OrOp (IntOp i32) (IntOp i32) (i2v 16 i32) (i2v 8 i32).

Definition flag_mask (a : loc) e :=
  BinOp (EqOp i32) (IntOp i32) (IntOp i32)
    (BinOp AndOp (IntOp i32) (IntOp i32) (use{IntOp i32} (Val a))%E e) e.

Section Masks.
  Context `{!refinedcG Σ}.

  Definition read_mask e mask : iProp Σ :=
    (□ ∀ Φ : val -> iProp Σ, (∀ v, ⌜int_value v mask⌝ -∗ Φ v) -∗ WP e {{ Φ }})%I.

  Lemma read_stride_mask : ⊢ read_mask stride_mask 24.
  Proof.
    iIntros "!>" (Φ) "HΦ". rewrite /stride_mask.
    iApply (wp_int_arithop _ _ _ _ 16 8 24); [done|done|done|done|].
    iIntros (v Hv). iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma read_flag_mask a v flags e mask :
    has_layout_loc a (it_layout i32) -> int_value v flags ->
    read_mask e mask -∗ reads_flag (a ↦ v) (flag_mask a e) (contains_mask flags mask).
  Proof.
    iIntros (Ha Hv) "#Hmask !>". iIntros (Φ) "Ha HΦ".
    rewrite /flag_mask. iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply "Hmask". iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ flags mask (Z.land flags mask)); [done|done|done|done|].
    iIntros (w Hw). iNext. iApply wp_right_operand. iApply "Hmask". iIntros (z Hz).
    iApply (wp_int_eq _ _ _ (Z.land flags mask) mask); [by eapply val_to_of_Z|done|]. iNext.
    iApply ("HΦ" with "[] Ha"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_request_bit a v flags bit :
    has_layout_loc a (it_layout i32) -> int_value v flags -> 0 <= bit ->
    val_to_Z (i2v (2^bit) i32) i32 = Some (2^bit) ->
    ⊢ reads_flag (a ↦ v) (flag_mask a (Val (i2v (2^bit) i32))) (Z.testbit flags bit).
  Proof.
    intros Ha Hv Hbit Hval. rewrite -(single_flag flags bit Hbit).
    iApply (read_flag_mask _ _ _ _ _ Ha Hv).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma read_strides_flag a v flags :
    has_layout_loc a (it_layout i32) -> int_value v flags ->
    ⊢ reads_flag (a ↦ v) (flag_mask a stride_mask) (need_strides flags).
  Proof.
    intros Ha Hv. rewrite -stride_flags. iApply (read_flag_mask _ _ _ _ _ Ha Hv).
    iApply read_stride_mask.
  Qed.

  Definition readonly_conflict a b :=
    LogicalAnd (IntOp i32) (IntOp i32) i32 (flag_mask a (Val (i2v 1 i32))) (flag_is b 1).

  Lemma read_conflict a b v u flags ro :
    has_layout_loc a (it_layout i32) -> has_layout_loc b (it_layout i32) ->
    int_value v flags -> int_value u (bool_to_Z ro) ->
    ⊢ reads_flag (a ↦ v ∗ b ↦ u) (readonly_conflict a b) (write_request flags && ro).
  Proof.
    intros Ha Hb Hv Hu. iApply flag_and.
    - iPoseProof (read_request_bit a v flags 0 Ha Hv ltac:(done) ltac:(done)) as "#Hbit".
      iApply (flag_access with "[] Hbit"). iIntros "!> [$ Hb] Ha". by iFrame.
    - iIntros "!> _".
      iPoseProof (read_flag_eq _ _ _ 1 Hb Hu ltac:(done)) as "#Hro".
      have Heq : Z.eqb (bool_to_Z ro) 1 = ro by destruct ro.
      rewrite Heq. iApply (flag_access with "[] Hro"). iIntros "!> [Ha $] Hb". by iFrame.
  Qed.
End Masks.
