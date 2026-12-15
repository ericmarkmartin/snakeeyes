From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Codecs Representation.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference.

Section Representation.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : render_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition render_spec op (api : loc) : iProp Σ :=
    (□ ∀ p arg w, live_argument receiver p arg -∗ runtime w None -∗ WP call_ptr api p
      {{ v, live_argument receiver p arg ∗ object_post runtime owned_ref (render model op arg w) v }})%I.

  Definition format_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x spec w, receiver p x -∗ live_argument receiver q spec -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ live_argument receiver q spec ∗
        object_post runtime owned_ref (format_call model x spec w) v }})%I.

  Definition buffer_from_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗ WP call_ptr api p {{ v,
      receiver p x ∗ object_post runtime owned_ref (buffer_from model kind x w) v }})%I.

  Definition bytes_repr_spec (api : loc) : iProp Σ :=
    (□ ∀ p i x smart data w, ⌜val_to_Z i i32 = Some smart⌝ -∗
      ⌜buffer (codecs model) Bytes w x = Some data⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index api p i {{ v, receiver p x ∗ object_post runtime owned_ref
        (build (strings (codecs model)) (bytes_literal smart data) w) v }})%I.
End Representation.
