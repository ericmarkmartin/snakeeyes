From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Floating DoubleConversion FloatInput FloatText.
Require SnakeEyes.Iris.FloatText.
From SnakeEyes.CAPI Require Import Unary Reference ObjectCall Floating.

Section Input.
  Context `{!refinedcG Σ} {W O E D R : Type}.
  Variable m : float_input W O E D R.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition input_spec api := Iris.FloatText.input_spec m runtime receiver
    (object_binding owned (call_ptr api)).

  Theorem input_equiv api :
    input_spec api ⊣⊢ (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗ object_post runtime owned (read_float m x w) v }})%I.
  Proof.
    symmetry. exact (object_call_equiv runtime receiver owned (call_ptr api) (read_float m)).
  Qed.

  Theorem input_refines api :
    stable (scalar m) -> text_stable m -> buffer_values m -> covered m ->
    input_spec api -∗ parse_spec (floats (numbers (scalar m))) runtime receiver owned api.
  Proof.
    intros Hfree Hd Hb Hcover. rewrite parse_spec_equiv.
    exact (Iris.FloatText.project_input m runtime receiver (object_binding owned (call_ptr api)) Hfree Hd Hb Hcover).
  Qed.
End Input.
