From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIPrefix UnicodeUnit UnicodeClass UnicodeJoinSource
  UnicodeSliceRoute UnicodeSliceSpan UnicodeByteBound UnicodeSliceGuard.
Require SnakeEyes.CPython.UnicodeUnitsCode.

Local Open Scope Z_scope.

(* Round the byte immediately after the terminator up to an
   eight-byte boundary. This accounts for the last word test
   regardless of where the substring starts or ends. *)
Definition us_padding (p : loc) (s : text) :=
  Z.to_nat (8 - (p.2 + Z.of_nat (length s)) mod 8).

Lemma us_padding_range p s : (1 ≤ us_padding p s ≤ 8)%nat.
Proof.
  rewrite /us_padding. pose proof (Z.mod_pos_bound (p.2 + Z.of_nat (length s)) 8 ltac:(lia)). lia.
Qed.

Lemma us_terminator p s :
  (p.2 + Z.of_nat (length s) + 1) mod 8 = 0 -> us_padding p s = 1%nat.
Proof.
  rewrite /us_padding. set z := p.2 + Z.of_nat (length s).
  rewrite -(Z.add_mod_idemp_l z 1 8) //.
  have := Z.mod_pos_bound z 8 ltac:(lia).
  destruct (decide (z mod 8 = 7)) as [Heq|Hne].
  - by rewrite Heq.
  - rewrite (Z.mod_small (z mod 8 + 1) 8); lia.
Qed.

Lemma us_element_room p x s i j bs :
  class_width (ui_class x) = ByteWidth -> 0 ≤ i < character_count s ->
  byte_val <$> bs = ul_slice s i j ->
  ub_room (ul_start p x i) bs (us_available s i + us_padding (ui_payload p x) s).
Proof.
  intros Hbyte Hi Heq. right.
  apply (f_equal (@length Z)) in Heq.
  rewrite length_fmap /ul_slice length_take length_drop in Heq.
  rewrite /us_available /us_padding /ul_start /class_kind Hbyte /unit_kind /scanned /scan_size.
  rewrite /character_count in Hi. have := scan_prefix_bound bs. simpl. unfold addr. lia.
Qed.

Section Guard.
  Context `{!refinedcG Σ}.

  Lemma us_guard_aligned api p x s i j :
    class_width (ui_class x) = ByteWidth -> 0 ≤ i < character_count s ->
    fntbl_entry api UnicodeUnitsCode.impl_ucs1lib_find_max_char -∗
    loc_in_bounds (ui_payload p x) (length s + us_padding (ui_payload p x) s) -∗
    us_guard api p x s i j.
  Proof.
    intros Hbyte Hi. by apply (us_guard_extra _ _ _ _ _ _ _ Hbyte Hi
      (λ bs, us_element_room _ _ _ _ _ bs Hbyte Hi)).
  Qed.
End Guard.
