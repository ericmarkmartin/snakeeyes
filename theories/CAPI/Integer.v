From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Integer.
From SnakeEyes.CAPI Require Import Unary.

Section Integer.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable payload : World -> Object -> option Z.
  (* Constructing the indicated error can affect the runtime world. *)
  Variable raise_error : conversion_error -> World -> Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver : loc -> Object -> iProp Σ.

  Definition as_ssize_post p o w v : iProp Σ :=
    (receiver p o ∗
     match as_ssize (max_int ssize_t) (payload w o) with
     | Returned n => ⌜val_to_Z v ssize_t = Some (ssize_value n)⌝ ∗ runtime w None
     | Raised why => ⌜val_to_Z v ssize_t = Some (-1)⌝ ∗
         ∃ e after, ⌜raise_error why w e after⌝ ∗ runtime after (Some e)
     end)%I.

  Definition as_ssize_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ as_ssize_post p o w }})%I.
End Integer.
