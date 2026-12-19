From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIMask UnicodeUnit UnicodeClass UnicodeJoinSource
  UnicodeJoinText UnicodeOrder MemCompare.

Local Open Scope Z_scope.

(* Preserve CPython's choice of algorithm by physical width. Wide
   comparison stops on an embedded zero, even in over-wide storage. *)
Definition uca_result width (s t : text) :=
  match width with ByteWidth => compare_text s t | _ => compare_wide_ascii s t end.

Definition uca_consistent width (s : text) :=
  0 ∈ s -> width = ByteWidth ∨ existsb (λ n, 255 <? n) s = true.

Lemma uca_without_zero s t :
  0 ∉ s -> compare_wide_ascii s t = compare_text s t.
Proof.
  induction s as [|x s IH] in t |- *; intros Hzero; destruct t as [|y t]; try done.
  apply not_elem_of_cons in Hzero as [Hx Hs].
  rewrite /= (proj2 (Z.eqb_neq x 0) (not_eq_sym Hx)). by rewrite IH.
Qed.

Lemma uca_byte_small s :
  Forall (λ n, n ∈ u8) s -> existsb (λ n, 255 <? n) s = false.
Proof.
  induction 1 as [|x s Hx Hs IH]; first done.
  change (0 ≤ x ≤ 255) in Hx. rewrite /= (proj2 (Z.ltb_ge 255 x) ltac:(lia)). done.
Qed.

Lemma uca_result_agrees width s t :
  Forall (λ n, n ∈ unit_type width) s -> uca_consistent width s ->
  uca_result width s t = compare_ascii s t.
Proof.
  intros Hfit Hwide. rewrite /compare_ascii.
  destruct (decide (0 ∈ s)) as [H0 | H0]; last first.
  { rewrite uca_without_zero //.
    destruct width; rewrite /uca_result; try rewrite uca_without_zero //;
      by destruct (existsb _ s). }
  destruct (Hwide H0) as [->|Hwidth].
  - by rewrite uca_byte_small.
  - rewrite Hwidth. destruct width; try done. by rewrite uca_byte_small in Hwidth.
Qed.

Lemma uca_result_int width s t :
  val_to_Z (i2v (uca_result width s t) i32) i32 = Some (uca_result width s t).
Proof.
  have Hn : Z.sgn (compare_wide_ascii s t) = compare_wide_ascii s t.
  { induction s as [|x s IH] in t |- *; destruct t as [|y t]; try done.
    simpl. destruct (x =? 0), (x <? y), (y <? x); done. }
  destruct width; rewrite /uca_result; [rewrite -(uo_sign s t)|rewrite -Hn|rewrite -Hn].
  - by destruct (compare_text s t).
  - by destruct (compare_wide_ascii s t).
  - by destruct (compare_wide_ascii s t).
Qed.

(* This row needs extra information if a model chooses by contents. *)
Example uca_overwide :
  uca_result ShortWidth [0; 1] [97] = 1 ∧ compare_ascii [0; 1] [97] = -1.
Proof. done. Qed.
