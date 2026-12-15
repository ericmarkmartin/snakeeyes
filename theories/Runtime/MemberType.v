From Stdlib Require Import ZArith List Lia Bool.
From SnakeEyes.Runtime Require Import Text DescriptorDefs.
Import ListNotations.
Local Open Scope Z_scope.

(* LP64. Conversion policy and storage width are separate, e.g. an
   unsigned char is converted via signed long, unlike unsigned int. *)
Inductive format :=
| Small (signed : bool) (bits : Z)
| SignedWord (ssize : bool)
| UnsignedWord (bits : Z)
| BoolField | Character
| StringField (in_place : bool)
| Reference (strict : bool)
| RealField (single : bool)
| AlwaysNone | Unknown.

Definition format_of (code : Z) :=
  match code with
  | 0 => Small true 16
  | 1 => Small true 32
  | 2 | 17 => SignedWord false
  | 3 => RealField true
  | 4 => RealField false
  | 5 => StringField false
  | 6 => Reference false
  | 7 => Character
  | 8 => Small true 8
  | 9 => Small false 8
  | 10 => Small false 16
  | 11 => UnsignedWord 32
  | 12 | 18 => UnsignedWord 64
  | 13 => StringField true
  | 14 => BoolField
  | 16 => Reference true
  | 19 => SignedWord true
  | 20 => AlwaysNone
  | _ => Unknown
  end.

Definition layout d := format_of (member_type d).
Definition long_max := 2 ^ 63 - 1.
Definition ulong_max := 2 ^ 64 - 1.
Definition low (signed : bool) bits := if signed then - (2 ^ (bits - 1)) else 0.
Definition high signed bits := low signed bits + 2 ^ bits - 1.
Definition in_field signed bits n := low signed bits <= n <= high signed bits.
Definition truncate signed bits n :=
  low signed bits + (n - low signed bits) mod (2 ^ bits).
Definition fits signed bits n :=
  (low signed bits <=? n) && (n <=? high signed bits).

Lemma truncate_fits signed bits n :
  0 < bits -> in_field signed bits (truncate signed bits n).
Proof.
  intros Hb. unfold truncate, in_field, high.
  pose proof (Z.mod_pos_bound (n - low signed bits) (2^bits)
    (Z.pow_pos_nonneg 2 bits ltac:(lia) ltac:(lia))). lia.
Qed.

Lemma fits_exact signed bits n :
  fits signed bits n = true -> truncate signed bits n = n.
Proof.
  unfold fits, truncate, high. rewrite andb_true_iff, !Z.leb_le.
  intros [Hlo Hhi]. rewrite Z.mod_small; lia.
Qed.

Inductive field (O D : Type) :=
| Number (n : Z)
| ObjectField (value : option O)
| BytesField (bytes : option text)
| Real (d : D)
| Unused.
Arguments Number {O D} _.
Arguments ObjectField {O D} _.
Arguments BytesField {O D} _.
Arguments Real {O D} _.
Arguments Unused {O D}.

Definition c_bytes (s : text) := Forall (fun b => 0 < b <= 255) s.

Definition valid {O D} (kind : format) (v : field O D) :=
  match kind, v with
  | Small sign width, Number n => in_field sign width n
  | SignedWord _, Number n => in_field true 64 n
  | UnsignedWord bits, Number n => in_field false bits n
  | BoolField, Number n => in_field true 8 n
  | Character, Number b => in_field false 8 b
  | StringField _, BytesField (Some s) => c_bytes s
  | StringField false, BytesField None => True
  | Reference _, ObjectField _ => True
  | RealField _, Real _ => True
  | AlwaysNone, Unused | Unknown, Unused => True
  | _, _ => False
  end.

Inductive warning := Truncated | NegativeUnsigned.
Inductive member_error :=
| RelativeOffset | BadMember | ReadOnly | CannotDelete | MissingValue
| NeedBool | NeedChar | InvalidCharacterByte | FixedString.

Lemma char_truncation :
  fits true 8 255 = false /\ truncate true 8 255 = -1 /\
  fits false 8 (-1) = false /\ truncate false 8 (-1) = 255.
Proof. repeat split; reflexivity. Qed.
