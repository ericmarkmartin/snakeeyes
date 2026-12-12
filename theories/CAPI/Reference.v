From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result.
From SnakeEyes.CAPI Require Import Unary.

Section Reference.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  (* One strong reference for a non-null result. The token is independent
     of any other reference the caller may hold to the same object. *)
  Definition optional_ref (obj : option Object) (v : val) : iProp Σ :=
    match obj with
    | None => ⌜val_to_loc v = Some NULL_loc⌝
    | Some o => (∃ p, ⌜val_to_loc v = Some p /\ p.2 <> 0⌝ ∗ owned_ref p o)%I
    end.

  Definition new_ref_result (out : api_result Object Exception) after v : iProp Σ :=
    let '(obj, err) := encode_result (@Some Object) None out in
    (optional_ref obj v ∗ runtime after err)%I.

  (* Lift a runtime relation returning a new reference to a C postcondition. *)
  Definition object_post (action : api_result Object Exception -> World -> Prop) v : iProp Σ :=
    (∃ out after, ⌜action out after⌝ ∗ new_ref_result out after v)%I.

  (* Py_IncRef, including its null no-op. *)
  Definition live_argument (p : loc) (obj : option Object) : iProp Σ :=
    match obj with
    | None => ⌜p = NULL_loc⌝
    | Some o => (⌜p.2 <> 0⌝ ∗ receiver p o)%I
    end.

  Definition incref_spec (f : loc) : iProp Σ :=
    (□ ∀ p obj w err, live_argument p obj -∗ runtime w err -∗
       WP call_ptr f p {{ _, live_argument p obj ∗ optional_ref obj (val_of_loc p) ∗
                            runtime w err }})%I.

  (* Py_DecRef may run arbitrary cleanup when the last reference goes
     away. The release relation includes any resulting re-entrant calls. *)
  Variable release : Object -> option Exception -> World -> World -> Prop.

  Definition drop_effect (obj : option Object) err w after : Prop :=
    match obj with None => after = w | Some o => release o err w after end.

  Definition decref_spec (f : loc) : iProp Σ :=
    (□ ∀ v obj w err, optional_ref obj v -∗ runtime w err -∗
       WP Call (Val f) [Val v] {{ _, ∃ after,
         ⌜drop_effect obj err w after⌝ ∗ runtime after err }})%I.
End Reference.

(* A pointer borrowed at w can be promoted when the binding establishes
   liveness at the current world. An old address alone does not suffice. *)
Definition borrowed {W O} (live : W -> O -> Prop) (address : W -> O -> loc)
    (w : W) (obj : option O) (v : val) :=
  match obj with
  | None => val_to_loc v = Some NULL_loc
  | Some o => live w o /\ val_to_loc v = Some (address w o) /\ (address w o).2 <> 0
  end.

Section Promotion.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition newref_spec (api : loc) : iProp Σ :=
    (□ ∀ p o w err, live_argument receiver p (Some o) -∗ runtime w err -∗
      WP call_ptr api p {{ v, ⌜val_to_loc v = Some p⌝ ∗ live_argument receiver p (Some o) ∗
        optional_ref owned_ref (Some o) v ∗ runtime w err }})%I.

  Definition xnewref_spec (live : World -> Object -> Prop) (address : World -> Object -> loc)
      (api : loc) : iProp Σ :=
    (□ ∀ v obj w err, ⌜borrowed live address w obj v⌝ -∗ runtime w err -∗
      WP Call (Val api) [Val v] {{ r, ⌜val_to_loc r = val_to_loc v⌝ ∗
        optional_ref owned_ref obj r ∗ runtime w err }})%I.
End Promotion.
