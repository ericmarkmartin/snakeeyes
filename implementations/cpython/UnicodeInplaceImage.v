From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Span UnicodeInplaceMath.

Local Open Scope Z_scope.

(* On shrinking, the final unit of the preserved allocation is
   replaced by zero. On growth the remaining units stay arbitrary. *)
Definition uin_image width n (old raw : val) :=
  ∃ payload, Z.of_nat (length payload) = unit_kind width * n ∧
    prefix_preserved old payload ∧ raw = payload ++ i2v 0 (unit_type width).

Lemma uin_terminated_size width n (payload : val) :
  Z.of_nat (length payload) = unit_kind width * n ->
  Z.of_nat (length (payload ++ i2v 0 (unit_type width))) = uin_sizeof width n.
Proof.
  intros Hsize. rewrite length_app i2v_length Nat2Z.inj_add Hsize unit_scale /uin_sizeof.
  ring.
Qed.

Lemma uin_image_length width n old raw :
  uin_image width n old raw -> Z.of_nat (length raw) = uin_sizeof width n.
Proof. intros (payload & Hsize & _ & ->). by apply uin_terminated_size. Qed.

Lemma uin_image_split width n old (raw : val) :
  0 < n -> resized (max_int i64) (Some old) (uin_sizeof width n) raw ->
  ∃ payload tail, raw = payload ++ tail ∧
    Z.of_nat (length payload) = unit_kind width * n ∧
    length tail = ly_size (it_layout (unit_type width)) ∧
    prefix_preserved old payload.
Proof.
  intros Hn (_ & Hsize & Hprefix).
  set k := Z.to_nat (unit_kind width * n).
  have Hk : Z.of_nat k = unit_kind width * n.
  { rewrite /k Z2Nat.id; first done. have := unit_positive width. nia. }
  have Hsize' : length raw = (k + ly_size (it_layout (unit_type width)))%nat.
  { apply Nat2Z.inj. rewrite Nat2Z.inj_add Hsize Hk unit_scale /uin_sizeof. ring. }
  exists (take k raw), (drop k raw). split; first by rewrite take_drop.
  split; first by rewrite length_take Nat.min_l; last lia.
  split; first by rewrite length_drop; lia.
  unfold prefix_preserved in Hprefix |- *.
  rewrite length_take (Nat.min_l k (length raw)); last lia.
  apply (f_equal (take (Nat.min (length old) k))) in Hprefix.
  rewrite !take_take Nat.min_l in Hprefix; last lia.
  by rewrite take_take (Nat.min_l (Nat.min (length old) k) k); last lia.
Qed.

Lemma uin_zero_aligned r width n :
  has_layout_loc r void* ->
  has_layout_loc (unit_address r width n) (it_layout (unit_type width)).
Proof.
  intros Hr. apply has_layout_loc_offset_loc; first by destruct width; exists 1.
  eapply has_layout_loc_trans; first exact Hr. destruct width; vm_compute; lia.
Qed.
