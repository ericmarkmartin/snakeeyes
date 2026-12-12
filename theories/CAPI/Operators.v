From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Operators.
From SnakeEyes.CAPI Require Import Binary Reference.

Section Operators.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable model : operator_model World Object Slot Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition binary_post request p q x y w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ ∃ out after,
      ⌜binary_call model request x y w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition binary_spec request (api : loc) : iProp Σ :=
    (□ ∀ p q x y w, receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP call_pair api p q {{ binary_post request p q x y w }})%I.
End Operators.

From SnakeEyes.CAPI Require Import Ternary.

Section Power.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable model : power_model World Object Slot Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition power_post how p q r x y z w v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ receiver r z ∗ ∃ out after,
      ⌜power_call model how x y z w out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition power_spec how (api : loc) : iProp Σ :=
    (□ ∀ p q r x y z w, receiver p x -∗ receiver q y -∗ receiver r z -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) r {{ power_post how p q r x y z w }})%I.
End Power.
