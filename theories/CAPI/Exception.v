From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception.
From SnakeEyes.CAPI Require Import Reference.

Section Exception.
  Context `{!refinedcG Σ}.
  Context {World Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable exception_type : World -> Exception -> loc.

  (* Inspecting the indicator borrows the exception type and preserves the
     current exception. Returning the address grants no ownership or incref. *)
  Definition indicator_value (w : World) (err : option Exception) (v : val) : Prop :=
    match err with
    | None => val_to_loc v = Some NULL_loc
    | Some e => val_to_loc v = Some (exception_type w e) /\ (exception_type w e).2 <> 0
    end.

  Definition occurred_spec (f : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
       WP Call (Val f) [] {{ v, ⌜indicator_value w err v⌝ ∗ runtime w err }})%I.

  Definition clear_spec (release : Exception -> World -> World -> Prop) (f : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
       WP Call (Val f) [] {{ _, ∃ after, ⌜clear_effect release err w after⌝ ∗ runtime after None }})%I.

  (* Each owned_ref resource accounts for one strong reference to the
     exception instance. The binding supplies its representation. *)
  Variable owned_ref : loc -> Exception -> iProp Σ.

  Definition exception_reference := optional_ref owned_ref.

  Definition get_raised_spec (f : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
       WP Call (Val f) [] {{ v, exception_reference err v ∗ runtime w None }})%I.

  (* Releasing the old reference can run finalizers while the replacement
     is installed. Parameterize the effects by that replacement. *)
  Definition set_raised_spec
      (release : option Exception -> Exception -> World -> World -> Prop) (f : loc) : iProp Σ :=
    (□ ∀ w old next v, exception_reference next v -∗ runtime w old -∗
       WP Call (Val f) [Val v] {{ _, ∃ after,
         ⌜clear_effect (release next) old w after⌝ ∗ runtime after next }})%I.
End Exception.
