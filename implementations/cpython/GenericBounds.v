From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo ObjectInit.
From SnakeEyes.CAPI Require Import Stack Branch ObjectInit.
From SnakeEyes.CPython Require Import TruthOps.

Local Open Scope Z_scope.

Definition align_mask := Z.land (Z.ones 64) (Z.lnot (Z.ones 3)).

Lemma align_size x :
  0 ≤ x ≤ max_int i64 -> Z.land (x + 7) align_mask = padded 8 x.
Proof.
  intros Hrange. rewrite /align_mask Z.land_assoc Z.land_ones; last done.
  rewrite Z.mod_small; last (change (0 ≤ x ≤ 2^63 - 1) in Hrange; lia).
  rewrite -Z.sub_land_same_l Z.land_ones; last done.
  change (x + 7 - (x + 7) mod 8 = (x + 7) / 8 * 8).
  pose proof (Z.div_mod (x+7) 8 ltac:(lia)). lia.
Qed.

Lemma variable_bounds l n :
  generic_fits c_target l n ->
  n + 1 ∈ i64 ∧ n + 1 ∈ u64 ∧ basicsize l ∈ u64 ∧ itemsize l ∈ u64 ∧
  (n+1) * itemsize l ∈ u64 ∧
  0 ≤ extent l (n+1) ≤ max_int i64 ∧ extent l (n+1) + 7 ∈ u64.
Proof.
  intros Hfits. destruct (generic_capacity _ _ _ Hfits) as (_ & He & Hb & Ht).
  destruct Hfits as [(_ & _ & Hi & _ & _ & Hbase) [[Hn Hmax] _]].
  have Hbase' : 16 ≤ basicsize l.
  { rewrite /header in Hbase. destruct (shape l 0); simpl in Hbase; lia. }
  change (n < 2^63 - 1) in Hmax. change (total c_target l n ≤ 2^63 - 1) in Ht.
  rewrite /extent in He |- *.
  change (-2^63 ≤ n + 1 ≤ 2^63 - 1 ∧ 0 ≤ n + 1 ≤ 2^64 - 1 ∧
          0 ≤ basicsize l ≤ 2^64 - 1 ∧ 0 ≤ itemsize l ≤ 2^64 - 1 ∧
          0 ≤ (n+1) * itemsize l ≤ 2^64 - 1 ∧
          0 ≤ basicsize l + itemsize l * (n+1) ≤ 2^63 - 1 ∧
          0 ≤ basicsize l + itemsize l * (n+1) + 7 ≤ 2^64 - 1). nia.
Qed.

Definition alignment_delta :=
  UnOp (CastOp (IntOp u64)) (IntOp i32)
    (BinOp SubOp (IntOp i32) (IntOp i32) (Val (i2v 8 i32)) (Val (i2v 1 i32))).

Section Mask.
  Context `{!refinedcG Σ}.

  Lemma wp_alignment_delta (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v u64 = Some 7⌝ -∗ Φ v) -∗ WP alignment_delta {{ Φ }}.
  Proof.
    iIntros "Hnext". rewrite /alignment_delta. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 8 1 7); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ 7); [by eapply val_to_of_Z|done|].
    iIntros (v Hv). by iApply "Hnext".
  Qed.

  Lemma wp_unsigned_complement v n bits (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some n ->
    val_of_Z (Z_lunot (bits_per_int u64) n) u64 None = Some bits ->
    ▷ Φ bits -∗ WP UnOp NotIntOp (IntOp u64) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv Hmask) "HΦ". iApply (wp_unop_det_pure bits); last done.
    intros σ r. split.
    - inversion 1; simplify_eq. rewrite (_ : it_signed u64 = false) in H2; last done.
      by rewrite Hmask in H2; congruence.
    - intros ->. eapply NotIntOpI; [exact Hv|exact Hmask].
  Qed.

  Lemma wp_alignment_mask (Φ : val -> iProp Σ) :
    Φ (i2v align_mask u64) -∗ WP UnOp NotIntOp (IntOp u64) alignment_delta {{ Φ }}.
  Proof.
    iIntros "HΦ". iApply wp_operand. iApply wp_alignment_delta. iIntros (v Hv).
    iApply (wp_unsigned_complement _ _ (i2v align_mask u64) _ Hv); [done|by iNext].
  Qed.

  Lemma wp_pad_size (e : expr) x (P : iProp Σ) (Φ : val -> iProp Σ) :
    0 ≤ x ≤ max_int i64 -> WP e {{ v, ⌜val_to_Z v u64 = Some x⌝ ∗ P }} -∗
    (∀ u, ⌜val_to_Z u u64 = Some (padded 8 x)⌝ -∗ P -∗ Φ u) -∗
    WP BinOp AndOp (IntOp u64) (IntOp u64)
      (BinOp AddOp (IntOp u64) (IntOp u64) e alignment_delta)
      (UnOp NotIntOp (IntOp u64) alignment_delta) {{ Φ }}.
  Proof.
    iIntros (Hx) "He Hnext". iApply wp_left_operand. iApply wp_left_operand.
    iApply (wp_wand with "He"). iIntros (v) "[%Hv HP]". iApply wp_right_operand.
    iApply wp_alignment_delta. iIntros (k Hk).
    iApply (wp_int_arithop _ _ _ _ x 7 (x+7)); [done|done|done| |].
    { change (0 ≤ x ≤ 2^63 - 1) in Hx. change (0 ≤ x + 7 ≤ 2^64 - 1). lia. }
    iIntros (r Hr). iNext. iApply wp_right_operand. iApply wp_alignment_mask.
    iApply (wp_int_arithop _ _ _ _ (x+7) align_mask (Z.land (x+7) align_mask));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (u Hu). iNext. iApply ("Hnext" with "[] HP"). iPureIntro. rewrite -(align_size _ Hx).
    by eapply val_to_of_Z.
  Qed.
End Mask.
