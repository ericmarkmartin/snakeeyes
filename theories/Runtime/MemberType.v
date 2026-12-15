From Stdlib Require Import ZArith List Lia Bool.
From SnakeEyes.Runtime Require Import Text DescriptorDefs.
From SnakeEyes.Runtime Require Export IntegerWidths.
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
