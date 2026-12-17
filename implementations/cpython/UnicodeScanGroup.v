From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Widen UnicodeJoinProbe
  UnicodeScanClass UnicodeScanBits UnicodeScanRead UnicodeScanWindow.

Local Open Scope Z_scope.

Definition us_at w a i :=
  us_cast w (unit_type (us_width w)) (us_promoted w) (us_load a (us_width w) i).
Definition us_or w (x y : expr) :=
  (x |{IntOp (us_promoted w), IntOp (us_promoted w)} y)%E.
Definition us_group w a :=
  let at_ := us_at w a in
  us_cast w (us_promoted w) (unit_type (us_width w))
    (us_or w (us_or w (us_or w (at_ 0%nat) (at_ 1%nat)) (at_ 2%nat)) (at_ 3%nat)).

Section Group.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Lemma read_us_or w x y n m R :
    n ∈ unit_type (us_width w) -> m ∈ unit_type (us_width w) ->
    uj_value R x (us_promoted w) n -∗ uj_value R y (us_promoted w) m -∗
    uj_value R (us_or w x y) (us_promoted w) (Z.lor n m).
  Proof.
    intros Hn Hm. iIntros "#Hx #Hy !>" (Φ) "HR Hnext".
    rewrite /us_or. iApply wp_left_operand. iApply ("Hx" with "HR"). iIntros (u Hu) "HR".
    iApply wp_right_operand. iApply ("Hy" with "HR"). iIntros (v Hv) "HR".
    have Hfit := us_promote_ok w _ (us_unit_or w _ _ Hn Hm).
    iApply (wp_int_arithop _ _ _ _ n m (Z.lor n m)); [done|done|done|done|].
    iIntros (z Hz). iNext. iApply ("Hnext" with "[] HR"). by iPureIntro; eapply val_to_of_Z.
  Qed.

  Lemma read_us_at w a d i x s R :
    Z.of_nat i ∈ i32 -> s !! i = Some x ->
    has_layout_loc d (it_layout (unit_type (us_width w))) -> x ∈ unit_type (us_width w) ->
    us_window d (us_width w) s R -∗
    uj_value (pointer_word a d ∗ R) (us_at w a i) (us_promoted w) x.
  Proof.
    iIntros (Hi Hx Hd Hfit) "#Hwindow".
    iApply read_us_cast; [by intros ->|by apply us_promote_ok|].
    by iApply (read_us_load _ _ _ _ _ _ _ Hi Hx Hd Hfit with "Hwindow").
  Qed.

  Lemma read_us_group w a d s R :
    length s = 4%nat -> has_layout_loc d (it_layout (unit_type (us_width w))) ->
    Forall (λ x, x ∈ unit_type (us_width w)) s ->
    us_window d (us_width w) s R -∗
    uj_value (pointer_word a d ∗ R) (us_group w a) (unit_type (us_width w)) (us_bits s).
  Proof.
    iIntros (Hlen Hd Hfit) "#Hwindow".
    iApply read_us_cast; [by intros ->|by apply us_bits_fit|].
    destruct s as [|u [|v [|x [|y [|? ?]]]]]; try discriminate.
    rewrite !Forall_cons in Hfit. destruct Hfit as (Hu & Hv & Hx & Hy & _).
    have Huv := us_unit_or w _ _ Hu Hv. have Huvx := us_unit_or w _ _ Huv Hx.
    rewrite us_bits_four.
    iApply (read_us_or _ _ _ _ _ _ Huvx Hy).
    2: by iApply (read_us_at w a d 3 y [u; v; x; y] R ltac:(done) ltac:(done) Hd Hy with "Hwindow").
    iApply (read_us_or _ _ _ _ _ _ Huv Hx).
    2: by iApply (read_us_at w a d 2 x [u; v; x; y] R ltac:(done) ltac:(done) Hd Hx with "Hwindow").
    iApply (read_us_or _ _ _ _ _ _ Hu Hv).
    - by iApply (read_us_at w a d 0 u [u; v; x; y] R ltac:(done) ltac:(done) Hd Hu with "Hwindow").
    - by iApply (read_us_at w a d 1 v [u; v; x; y] R ltac:(done) ltac:(done) Hd Hv with "Hwindow").
  Qed.
End Group.
