From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Probe SequenceCheck LongValue LongFields LongHelpers.

Local Open Scope string_scope.

Definition append_expr (x a i : loc) :=
  (((use{IntOp u64} (Val x)) <<{IntOp u64, IntOp u64}
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 30 i32))) |{IntOp u64, IntOp u64}
    (UnOp (CastOp (IntOp u64)) (IntOp u32) (digit_expr a i64 (use{IntOp i64} (Val i)))))%E.
Definition lost_expr (x prev : loc) :=
  (((use{IntOp u64} (Val x)) >>{IntOp u64, IntOp u64}
     (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 30 i32))) !={IntOp u64, IntOp u64, i32}
      (use{IntOp u64} (Val prev)))%E.
Definition min_expr (sign x : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (LtOp i32) (IntOp i32) (IntOp i32) (use{IntOp i32} (Val sign))%E (i2v 0 i32))
    (BinOp (EqOp i32) (IntOp u64) (IntOp u64) (use{IntOp u64} (Val x))%E (i2v 9223372036854775808 u64)).

Section Word.
  Context `{!refinedcG Σ}.

  (* CPython deliberately permits wraparound here. The comparison after
     the store tests whether the shift discarded any high bits. *)
  Lemma wp_shift_digit v shift x (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some x -> val_to_Z shift u64 = Some 30 ->
    (∀ r, ⌜val_to_Z r u64 = Some (shifted_word x)⌝ -∗ Φ r) -∗
    WP BinOp ShlOp (IntOp u64) (IntOp u64) (Val v) (Val shift) {{ Φ }}.
  Proof.
    iIntros (Hv Hshift) "HΦ".
    have Hx : 0 <= x := proj1 (val_to_Z_in_range _ _ _ Hv).
    have Hrange : shifted_word x ∈ u64 by apply int_modulus_mod_in_range.
    destruct (val_of_Z_is_Some None _ _ Hrange) as [r Hr].
    iApply (wp_binop_det_pure r); last first.
    { iNext. iApply "HΦ". iPureIntro. by eapply val_to_of_Z. }
    intros σ result. split.
    - inversion 1; simplify_eq/=.
      case_bool_decide; simplify_eq; by rewrite /shifted_word in Hr; congruence.
    - intros ->. eapply ArithOpII; [|exact Hv|exact Hshift|exact Hr].
      rewrite bool_decide_true; first done. by split.
  Qed.

  Lemma wp_append_digit xloc a iloc p xv iv x i d (Φ : val -> iProp Σ) :
    has_layout_loc xloc (it_layout u64) -> has_layout_loc a void* ->
    has_layout_loc iloc (it_layout i64) -> val_to_Z xv u64 = Some x ->
    val_to_Z iv i64 = Some i -> digit_ok d ->
    xloc ↦ xv -∗ a ↦ val_of_loc p -∗ iloc ↦ iv -∗ digit_cell p i d -∗
    (∀ v, ⌜val_to_Z v u64 = Some (append_digit x d)⌝ -∗
      xloc ↦ xv -∗ a ↦ val_of_loc p -∗ iloc ↦ iv -∗ digit_cell p i d -∗ Φ v) -∗
    WP append_expr xloc a iloc {{ Φ }}.
  Proof.
    iIntros (Hx Ha Hi Hxv Hiv Hd) "Hx Ha Hi Hcell HΦ".
    rewrite /append_expr. iApply wp_left_operand. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx". wp_bind.
    iApply (wp_cast_int _ _ (i2v 30 u64) 30); [done|done|]. iNext.
    iApply (wp_shift_digit _ _ x _ Hxv); first done. iIntros (r Hr).
    iApply wp_right_operand. iApply wp_operand. rewrite /digit_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi".
    iApply (wp_read_digit _ _ _ _ i _ _ Ha Hiv with "Ha Hcell").
    iIntros (u Hu) "Ha Hcell". iApply (wp_integer_cast _ _ d _ _ Hu).
    { change (0 <= d <= 2^64 - 1). rewrite /digit_ok in Hd. lia. }
    iIntros (z Hz).
    iApply (wp_int_arithop _ _ _ _ (shifted_word x) d (append_digit x d));
      [done|done|done|done|].
    iIntros (v Hv). iNext. iApply ("HΦ" with "[] Hx Ha Hi Hcell").
    iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma read_lost_bits xloc prev xv pv x d :
    has_layout_loc xloc (it_layout u64) -> has_layout_loc prev (it_layout u64) ->
    val_to_Z xv u64 = Some (append_digit x d) -> val_to_Z pv u64 = Some x ->
    ⊢ reads_flag (xloc ↦ xv ∗ prev ↦ pv) (lost_expr xloc prev) (loses_bits x d).
  Proof.
    iIntros (Hx Hp Hxv Hpv) "!>". iIntros (Φ) "[Hx Hp] HΦ".
    rewrite /lost_expr. iApply wp_left_operand. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx". wp_bind.
    iApply (wp_cast_int _ _ (i2v 30 u64) 30); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ (append_digit x d) 30 (append_digit x d ≫ 30));
      [done|done|done| |].
    { split; first done. exact (proj1 (val_to_Z_in_range _ _ _ Hxv)). }
    iIntros (u Hu). iNext. iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hp Hpv with "Hp"). iIntros "Hp".
    iApply (wp_int_ne _ _ _ (append_digit x d ≫ 30) x); [by eapply val_to_of_Z|done|].
    iNext. iApply ("HΦ" with "[] [$Hx $Hp]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wp_int_le (v u : val) it n m (Φ : val -> iProp Σ) :
    val_to_Z v it = Some n -> val_to_Z u it = Some m ->
    ▷ Φ (i2v (bool_to_Z (bool_decide (n <= m))) i32) -∗
    WP BinOp (LeOp i32) (IntOp it) (IntOp it) (Val v) (Val u) {{ Φ }}.
  Proof.
    iIntros (Hv Hu) "H".
    iApply (wp_binop_det_pure (i2v (bool_to_Z (bool_decide (n <= m))) i32)); last done.
    intros σ result. split.
    - inversion 1; simplify_eq/=.
      all: try match goal with H : val_of_Z _ _ None = Some _ |- _ =>
        rewrite val_of_Z_bool in H; congruence end.
    - intros ->. eapply RelOpII; [|exact Hv|exact Hu|apply val_of_Z_bool]. done.
  Qed.

  Lemma read_min_magnitude sign xloc sv xv s x :
    has_layout_loc sign (it_layout i32) -> has_layout_loc xloc (it_layout u64) ->
    val_to_Z sv i32 = Some s -> val_to_Z xv u64 = Some x ->
    ⊢ reads_flag (sign ↦ sv ∗ xloc ↦ xv) (min_expr sign xloc) (is_signed_min s x).
  Proof.
    iIntros (Hs Hx Hsv Hxv). rewrite /min_expr /is_signed_min. iApply flag_and.
    - iIntros "!>" (Φ) "[Hs Hx] HΦ". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hs Hsv with "Hs"). iIntros "Hs".
      iApply (wp_order _ _ _ s 0 false); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Hs $Hx]"). by rewrite i2v_bool_Some.
    - iIntros "!> _ !>" (Φ) "[Hs Hx] HΦ". iApply wp_left_operand.
      iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
      iApply (wp_int_eq _ _ _ x (2^63)); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Hs $Hx]"). by rewrite i2v_bool_Some.
  Qed.
End Word.
