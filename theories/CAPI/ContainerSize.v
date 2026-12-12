From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Length ContainerSize.
From SnakeEyes.CAPI Require Import Unary.

Section ContainerSize.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable view : container_view World Object (max_int ssize_t).
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  (* Contract for a live, fully initialized receiver of the required family. *)
  Definition container_size_spec kind (f : loc) : iProp Σ :=
    (□ ∀ p o w n, ⌜view kind w o = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_ptr f p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗
                           receiver p o ∗ runtime w None }})%I.
End ContainerSize.
