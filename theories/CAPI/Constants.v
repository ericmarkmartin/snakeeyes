From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Unary Binary Reference.

Inductive constant_access := StrongConstant | BorrowConstant.

Section Constants.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : constant_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  (* W ranges over the lifetime of this interpreter. The borrowed address
     stays valid after other API calls, including callbacks. *)
  Definition constant_post access n w err v : iProp Σ :=
    match constant_of_id n with
    | Some c =>
        let obj := Some (constant_object model c) in
        (⌜∀ later, borrowed live address later obj v⌝ ∗
          (if access is StrongConstant then optional_ref owned_ref obj v else emp) ∗
          runtime w err)%I
    | None => (⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜invalid_constant model n w err e after⌝ ∗ runtime after (Some e))%I
    end.

  Definition constant_spec access (api : loc) : iProp Σ :=
    (□ ∀ v n w err, ⌜val_to_Z v u32 = Some n⌝ -∗ runtime w err -∗
      WP Call (Val api) [Val v] {{ constant_post access n w err }})%I.

  Definition identity_post (x y : O) w err v : iProp Σ :=
    (⌜∃ n, val_to_Z v i32 = Some n /\ identity x y n⌝ ∗ runtime w err)%I.

  (* Aliases need only one proof of liveness. No __eq__ or __bool__ call. *)
  Definition identity_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x y w err,
      ⌜borrowed live address w (Some x) (val_of_loc p)⌝ -∗
      ⌜borrowed live address w (Some y) (val_of_loc q)⌝ -∗ runtime w err -∗
      WP call_pair api p q {{ identity_post x y w err }})%I.

  Definition singleton_spec op (api : loc) : iProp Σ :=
    (□ ∀ v x w err, ⌜borrowed live address w (Some x) v⌝ -∗ runtime w err -∗
      WP Call (Val api) [Val v]
        {{ identity_post x (constant_object model (singleton_of op)) w err }})%I.
End Constants.
