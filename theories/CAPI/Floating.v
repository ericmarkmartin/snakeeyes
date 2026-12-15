From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Floating.
From SnakeEyes.CAPI Require Import Unary Reference.

Section Floating.
  Context `{!refinedcG Σ}.
  Context {W O E D : Type}.
  Variable model : floating_model W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable decode : val -> option D.

  Definition represents v d := has_layout_val v (Layout 8 3) /\ decode v = Some d.

  Definition extract_post op p x w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜extract model op x w out after⌝ ∗
      let '(d, err) := encode_result id (minus_one model) out in
      ⌜represents v d⌝ ∗ runtime after err)%I.

  Definition extract_spec op (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ extract_post op p x w }})%I.

  Definition limit_spec which (api : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ WP Call (Val api) []
      {{ v, ⌜represents v (bound model which)⌝ ∗ runtime w err }})%I.

  Definition from_double_spec (ctor : D -> construction D) (api : loc) : iProp Σ :=
    (□ ∀ v d w, ⌜represents v d⌝ -∗ runtime w None -∗ WP Call (Val api) [Val v]
      {{ object_post runtime owned_ref (build model (ctor d) w) }})%I.

  Definition complex_spec (api : loc) : iProp Σ :=
    (□ ∀ v u r i w, ⌜represents v r⌝ -∗ ⌜represents u i⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val v; Val u]
        {{ object_post runtime owned_ref (build model (BoxComplex r i) w) }})%I.

  Definition parse_spec (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p
      {{ v, receiver p x ∗ object_post runtime owned_ref (parse_call model x w) v }})%I.

  Definition info_spec (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) []
      {{ object_post runtime owned_ref (info_call model w) }})%I.
End Floating.
