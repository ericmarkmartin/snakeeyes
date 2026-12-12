From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral.
From SnakeEyes.CAPI Require Import Unary Binary Reference.

Inductive extraction :=
| AsInt | AsLong | AsLongLong | AsSize | AsUnsignedLong | AsUnsignedLongLong
| AsUnsignedLongMask | AsUnsignedLongLongMask.

Definition target_type op :=
  match op with
  | AsInt => i32
  | AsLong | AsLongLong => i64
  | AsSize => size_t
  | _ => u64
  end.
Definition policy op :=
  match op with
  | AsInt | AsLong | AsLongLong => CheckedSigned
  | AsUnsignedLongMask | AsUnsignedLongLongMask => MaskUnsigned
  | _ => CheckedUnsigned
  end.

Inductive creation :=
| FromLong | FromLongLong | FromSsize | FromUnsignedLong | FromUnsignedLongLong
| FromSize | BoolFromLong.
Definition source_type op :=
  match op with
  | FromLong | FromLongLong | BoolFromLong => i64
  | FromSsize => ssize_t
  | FromSize => size_t
  | _ => u64
  end.
Definition kind op := match op with BoolFromLong => MakeBool | _ => MakeInt end.

Section Integral.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : integral_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition narrow_post op p obj w v : iProp Σ :=
    let it := target_type op in
    let sentinel := match policy op with CheckedSigned => -1 | _ => max_int it end in
    (receiver p obj ∗ ∃ out after, ⌜narrow model (policy op) (max_int it) obj w out after⌝ ∗
      let '(n, err) := encode_result id sentinel out in
      ⌜val_to_Z v it = Some n⌝ ∗ runtime after err)%I.

  Definition narrow_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj w, receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ narrow_post op p obj w }})%I.

  Definition overflow_post p slot obj w v : iProp Σ :=
    (receiver p obj ∗ ∃ out after flag, ⌜extract model CheckedSigned obj w out after⌝ ∗
      let '((n, sign), err) := encode_result (report_overflow (max_int i64)) (-1, 0) out in
      ⌜val_to_Z v i64 = Some n /\ val_to_Z flag i32 = Some sign⌝ ∗
      slot ↦ flag ∗ runtime after err)%I.

  Definition overflow_spec (api : loc) : iProp Σ :=
    (□ ∀ p slot obj w, receiver p obj -∗ slot ↦|it_layout i32| -∗ runtime w None -∗
      WP call_pair api p slot {{ overflow_post p slot obj w }})%I.

  Definition construct_post op n w v : iProp Σ :=
    (∃ out after, ⌜construct model (kind op) n w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition construct_spec op (api : loc) : iProp Σ :=
    (□ ∀ value n w, ⌜val_to_Z value (source_type op) = Some n⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val value] {{ construct_post op n w }})%I.
End Integral.
