From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Protocol Iteration.
From SnakeEyes.CAPI Require Import Unary Reference.

Section Iteration.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.
  Variable capabilities : World -> Object -> capability -> bool.
  Variable lookup : iteration_kind -> World -> Object -> option Slot.
  Variable invoke : iteration_kind -> iter_route Slot -> Object -> World ->
    api_result Object Exception -> World -> Prop.

  Definition get_iter_post kind p o w v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜get_iter_call capabilities lookup invoke kind o w out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition get_iter_spec kind (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ get_iter_post kind p o w }})%I.

  (* SelfIter returns the receiver itself with an additional strong reference. *)
  Definition self_iter_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
       WP call_ptr f p {{ v, ⌜val_to_loc v = Some p /\ p.2 <> 0⌝ ∗
         receiver p o ∗ owned_ref p o ∗ runtime w None }})%I.

  Variable advance : Object -> World -> api_result (option Object) Exception -> World -> Prop.
  Variable is_stop : Exception -> bool.
  Variable release_stop : Exception -> World -> World -> Prop.

  Definition next_post p o w v : iProp Σ :=
    (receiver p o ∗ ∃ item err after,
      ⌜next_call advance is_stop release_stop o w item err after⌝ ∗
      optional_ref owned_ref item v ∗ runtime after err)%I.

  Definition next_spec (f : loc) : iProp Σ :=
    (□ ∀ p o w, ⌜supports CheckIterator (capabilities w o) = true⌝ -∗
       receiver p o -∗ runtime w None -∗ WP call_ptr f p {{ next_post p o w }})%I.
End Iteration.
