From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Probe SequenceCheck
  LongValue LongFields LongHelpers LongWord LongHashBits LongHashValue IndexBounds.

Definition modulus_expr :=
  ((((UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32)) <<{IntOp u64, IntOp u64}
     (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 61 i32))) -{IntOp u64, IntOp u64}
     (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32))))%E.
Definition rotate_expr (x : loc) :=
  ((((use{IntOp u64} (Val x)) <<{IntOp u64, IntOp u64}
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 30 i32))) &{IntOp u64, IntOp u64}
      modulus_expr) |{IntOp u64, IntOp u64}
   ((use{IntOp u64} (Val x)) >>{IntOp u64, IntOp u64}
     (UnOp (CastOp (IntOp u64)) (IntOp i32)
      ((i2v 61 i32) -{IntOp i32, IntOp i32} (i2v 30 i32)))))%E.
Definition hash_sum_expr (x a i : loc) :=
  ((use{IntOp u64} (Val x)) +{IntOp u64, IntOp u64}
    (UnOp (CastOp (IntOp u64)) (IntOp u32) (digit_expr a i64 (use{IntOp i64} (Val i)))))%E.

Section HashOps.
  Context `{!refinedcG Σ}.

  Lemma wp_hash_modulus (Φ : val -> iProp Σ) :
    (∀ v, ⌜val_to_Z v u64 = Some hash_modulus⌝ -∗ Φ v) -∗
    WP modulus_expr {{ Φ }}.
  Proof.
    iIntros "HΦ". rewrite /modulus_expr. iApply wp_left_operand. wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext. wp_bind.
    iApply (wp_cast_int _ _ (i2v 61 u64) 61); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 1 61 (2^61)); [done|done|done|done|].
    iIntros (u Hu). iNext. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (2^61) 1 hash_modulus);
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (v Hv). iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_rotate_hash xloc xv x (Φ : val -> iProp Σ) :
    has_layout_loc xloc (it_layout u64) -> val_to_Z xv u64 = Some x ->
    xloc ↦ xv -∗
    (∀ v, ⌜val_to_Z v u64 = Some (rotate_hash x)⌝ -∗ xloc ↦ xv -∗ Φ v) -∗
    WP rotate_expr xloc {{ Φ }}.
  Proof.
    iIntros (Hx Hxv) "Hx HΦ".
    rewrite /rotate_expr. iApply wp_left_operand. iApply wp_left_operand. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx". wp_bind.
    iApply (wp_cast_int _ _ (i2v 30 u64) 30); [done|done|]. iNext.
    iApply (wp_shift_digit _ _ x _ Hxv); first done. iIntros (r Hr).
    iApply wp_right_operand. iApply wp_hash_modulus. iIntros (u Hu).
    iApply (wp_int_arithop _ _ _ _ (shifted_word x) hash_modulus
      (Z.land (shifted_word x) hash_modulus)); [done|done|done|done|].
    iIntros (l Hl). iNext.
    iApply wp_right_operand. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 61 30 31); [done|done|done|done|].
    iIntros (s Hs). iNext.
    iApply (wp_integer_cast _ _ 31); [by eapply val_to_of_Z|done|]. iIntros (q Hq).
    iApply (wp_int_arithop _ _ _ _ x 31 (x ≫ 31)); [done|done|done| |].
    { split; first done. exact (proj1 (val_to_Z_in_range _ _ _ Hxv)). }
    iIntros (h Hh). iNext.
    iApply (wp_int_arithop _ _ _ _ (Z.land (shifted_word x) hash_modulus) (x ≫ 31)
      (rotate_hash x)); [by eapply val_to_of_Z|by eapply val_to_of_Z|done|done|].
    iIntros (v Hv). iNext. iApply ("HΦ" with "[] Hx"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_hash_sum xloc a iloc p xv iv x i d (Φ : val -> iProp Σ) :
    has_layout_loc xloc (it_layout u64) -> has_layout_loc a void* ->
    has_layout_loc iloc (it_layout i64) -> val_to_Z xv u64 = Some (rotate_hash x) ->
    val_to_Z iv i64 = Some i -> 0 <= x < hash_modulus -> digit_ok d ->
    xloc ↦ xv -∗ a ↦ val_of_loc p -∗ iloc ↦ iv -∗ digit_cell p i d -∗
    (∀ v, ⌜val_to_Z v u64 = Some (rotate_hash x + d)%Z⌝ -∗
      xloc ↦ xv -∗ a ↦ val_of_loc p -∗ iloc ↦ iv -∗ digit_cell p i d -∗ Φ v) -∗
    WP hash_sum_expr xloc a iloc {{ Φ }}.
  Proof.
    iIntros (Hx Ha Hi Hxv Hiv Hrange Hd) "Hx Ha Hi Hcell HΦ".
    rewrite /hash_sum_expr. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
    iApply wp_right_operand. iApply wp_operand. rewrite /digit_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi".
    iApply (wp_read_digit _ _ _ _ i _ _ Ha Hiv with "Ha Hcell").
    iIntros (u Hu) "Ha Hcell". iApply (wp_integer_cast _ _ d _ _ Hu).
    { change (0 <= d <= 2^64 - 1). rewrite /digit_ok in Hd. lia. }
    iIntros (z Hz).
    iApply (wp_int_arithop _ _ _ _ (rotate_hash x) d (rotate_hash x + d));
      [done|done|done|exact (proj2 (hash_sum_range _ _ Hrange Hd))|].
    iIntros (v Hv). iNext. iApply ("HΦ" with "[] Hx Ha Hi Hcell").
    iPureIntro. by eapply val_to_of_Z.
  Qed.

  (* The sign has already been converted to a word. For a negative
     sign the multiplication wraps modulo 2^64, exactly as in C. *)
  Lemma wp_hash_product v w x s (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some x -> val_to_Z w u64 = Some (as_size_t s) ->
    (∀ r, ⌜val_to_Z r u64 = Some (as_size_t (x * s))⌝ -∗ Φ r) -∗
    WP BinOp MulOp (IntOp u64) (IntOp u64) (Val v) (Val w) {{ Φ }}.
  Proof.
    iIntros (Hv Hw) "HΦ".
    have Hrange : (x * as_size_t s) mod int_modulus u64 ∈ u64 by apply int_modulus_mod_in_range.
    destruct (val_of_Z_is_Some None _ _ Hrange) as [r Hr].
    iApply (wp_binop_det_pure r); last first.
    { iNext. iApply "HΦ". iPureIntro. rewrite -hash_product_word. by eapply val_to_of_Z. }
    intros σ result. split.
    - inversion 1; simplify_eq/=. congruence.
    - intros ->. eapply ArithOpII; [done|exact Hv|exact Hw|exact Hr].
  Qed.
End HashOps.
