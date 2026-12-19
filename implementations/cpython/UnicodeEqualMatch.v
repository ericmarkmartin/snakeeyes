From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeEqualEncoding.

Local Open Scope Z_scope.

Definition ue_space w (n : Z) :=
  match w with
  | UE1 => bool_decide (n = 0)
  | _ => bool_decide (n < Z.of_nat (ue_count w))
  end.

Definition ue_guard w c n :=
  match w with UE3 => surrogate c || ue_space w n | _ => ue_space w n end.

Lemma ue_guard_clear c n :
  0 ≤ n ->
  (ue_guard (ue_form c) c n = false ↔
    surrogate c = false ∧ Z.of_nat (ue_count (ue_form c)) ≤ n).
Proof.
  intros Hn. rewrite /ue_form.
  destruct (Z.ltb_spec c 128); [|destruct (Z.ltb_spec c 2048); [|destruct (Z.ltb_spec c 65536)]].
  all: cbn [ue_guard ue_space]; try rewrite orb_false_iff;
    rewrite bool_decide_eq_false; rewrite /surrogate /ue_count; cbn [ue_parts length];
    destruct (Z.leb_spec 55296 c), (Z.leb_spec c 57343); simpl; intuition lia.
Qed.

Fixpoint ue_diff (parts : list ue_part) (c : Z) (bytes : text) : bool :=
  match parts with
  | [] => false
  | a :: rest => bool_decide (bytes !! 0%nat ≠ Some (ue_octet c a)) ||
                 ue_diff rest c (drop 1 bytes)
  end.

Lemma ue_diff_match parts c bytes :
  ue_diff parts c bytes = false ↔ take (length parts) bytes = ue_octet c <$> parts.
Proof.
  induction parts as [|a parts IH] in bytes |- *; first done.
  rewrite /= orb_false_iff bool_decide_eq_false IH.
  destruct bytes as [|b bytes]; first by split; [intros [H _]; exfalso; apply H|].
  simpl. split.
  - intros [H ->]. destruct (decide (b = ue_octet c a)); first by subst.
    exfalso. apply H. congruence.
  - intros [= H E]. split; [intros Hne; apply Hne; congruence|done].
Qed.

Definition ue_failure w c bytes :=
  ue_guard w c (character_count bytes) || ue_diff (ue_parts w) c bytes.

Lemma ue_match c bytes :
  codepoint c ->
  (ue_failure (ue_form c) c bytes = false ↔
    surrogate c = false ∧ take (ue_count (ue_form c)) bytes = utf8_char c).
Proof.
  intros Hc. rewrite /ue_failure orb_false_iff ue_diff_match (ue_encoding c Hc)
    ue_guard_clear; last apply Nat2Z.is_nonneg.
  fold (ue_count (ue_form c)). split; first by intros [[H _] Htake].
  intros [H Htake]. split; last done. split; first done.
  have Hlen := f_equal (@length Z) Htake.
  rewrite length_take -(ue_encoding c Hc) length_fmap in Hlen.
  rewrite /character_count /ue_count in Hlen *. lia.
Qed.

Lemma ue_match_space c bytes :
  ue_failure (ue_form c) c bytes = false ->
  (ue_count (ue_form c) ≤ length bytes)%nat.
Proof.
  rewrite /ue_failure orb_false_iff (ue_guard_clear _ _ (Nat2Z.is_nonneg _)).
  intros [[_ H] _]. rewrite /character_count in H. lia.
Qed.

Lemma ue_same_prefix (xs a b : text) :
  same_text (xs ++ a) (xs ++ b) = same_text a b.
Proof.
  rewrite /same_text.
  match goal with |- (if ?d then _ else _) = (if ?e then _ else _) =>
    destruct d as [H|H], e as [E|E] end; try done.
  - exfalso. apply E. by apply (app_inv_head xs).
  - by subst.
Qed.

Lemma ue_continue c s bytes :
  codepoint c -> ue_failure (ue_form c) c bytes = false ->
  equal_utf8 (c :: s) bytes = equal_utf8 s (drop (ue_count (ue_form c)) bytes).
Proof.
  intros Hc H. apply ue_match in H as [Hs Htake]; last done.
  rewrite /equal_utf8 /= Hs /=. destruct (existsb surrogate s); first done.
  rewrite -Htake -{2}(take_drop (ue_count (ue_form c)) bytes). apply ue_same_prefix.
Qed.

Lemma ue_stop c s bytes :
  codepoint c -> ue_failure (ue_form c) c bytes = true ->
  equal_utf8 (c :: s) bytes = 0.
Proof.
  intros Hc H. rewrite /equal_utf8 /=.
  destruct (existsb surrogate s); first by rewrite orb_true_r.
  rewrite orb_false_r. destruct (surrogate c) eqn:Hs; first done.
  rewrite /same_text. match goal with |- (if ?d then _ else _) = _ => destruct d end; last done.
  exfalso. revert H. apply Bool.not_true_iff_false. apply ue_match; first done.
  subst bytes. split; first done. rewrite -(ue_encoding c Hc).
  have -> : ue_count (ue_form c) = length (ue_octet c <$> ue_parts (ue_form c))
    by rewrite length_fmap.
  by rewrite take_app_length.
Qed.
