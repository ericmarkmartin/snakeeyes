From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeFlags UnicodeUnit UnicodeNewCode.

Local Open Scope Z_scope.

(* Compact ASCII has its own header. For the remaining classes only
   the element size varies, including Latin-1 with one-byte units. *)
Inductive storage_class := CompactASCII | CompactLatin | CompactBMP | CompactWide.

Definition class_ascii c := match c with CompactASCII => true | _ => false end.
Definition class_width c :=
  match c with CompactBMP => ShortWidth | CompactWide => LongWidth | _ => ByteWidth end.
Definition class_kind c := unit_kind (class_width c).
Definition class_state c := state_code 0 (class_kind c) true (class_ascii c) false.
Definition class_header c : Z :=
  if class_ascii c then ly_size (layout_of struct_new_ascii)
  else ly_size (layout_of struct_new_compact).

Definition storage_for m :=
  if decide (m < 128) then CompactASCII else
  if decide (m < 256) then CompactLatin else
  if decide (m < 65536) then CompactBMP else CompactWide.

Definition allocation_limit c :=
  Z.quot (max_int i64 - class_header c) (class_kind c) - 1.
Definition allocation_size c n := class_header c + (n + 1) * class_kind c.

Lemma class_footprint c :
  class_header c = (if class_ascii c then 40 else 56) ∧
  1 ≤ class_kind c ≤ 4 ∧ class_state c ∈ u8.
Proof. by destruct c. Qed.

(* The division test in the source is exact for positive sizes. In
   particular it protects the signed intermediate multiplication, even
   though malloc itself accepts an unsigned size. *)
Lemma allocation_limit_exact c n :
  n ≤ allocation_limit c ↔ allocation_size c n ≤ max_int i64.
Proof.
  rewrite /allocation_limit /allocation_size.
  change (max_int i64) with 9223372036854775807.
  rewrite (proj1 (class_footprint c)). destruct c;
    cbn [class_ascii class_kind class_width unit_kind];
    match goal with |- context [Z.quot ?a ?b] => let n := eval vm_compute in (Z.quot a b) in change (Z.quot a b) with n end; lia.
Qed.

Lemma allocation_fits c n :
  0 < n -> n ≤ allocation_limit c ->
  (n + 1) ∈ i64 ∧ (n + 1) * class_kind c ∈ i64 ∧
  allocation_size c n ∈ i64 ∧ allocation_size c n ∈ size_t.
Proof.
  intros Hn Hlimit. apply allocation_limit_exact in Hlimit.
  have [Hheader [[Hlo Hhi] _]] := class_footprint c.
  rewrite /allocation_size in Hlimit |- *.
  have Hbase : 0 < class_header c by rewrite Hheader; destruct (class_ascii c); done.
  change (max_int i64) with 9223372036854775807 in Hlimit.
  change (-9223372036854775808 ≤ n + 1 ≤ 9223372036854775807 ∧
    -9223372036854775808 ≤ (n + 1) * class_kind c ≤ 9223372036854775807 ∧
    -9223372036854775808 ≤ class_header c + (n + 1) * class_kind c ≤ 9223372036854775807 ∧
    0 ≤ class_header c + (n + 1) * class_kind c ≤ 18446744073709551615).
  nia.
Qed.
