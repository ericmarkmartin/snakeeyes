From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Unary Binary Status Reference CString.

Section Errors.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition raised_post (action : E -> W -> Prop) : iProp Σ :=
    (∃ e after, ⌜action e after⌝ ∗ runtime after (Some e))%I.

  Definition set_none_spec (api : loc) : iProp Σ :=
    (□ ∀ p cls w, ⌜class_valid (exceptions model) w cls⌝ -∗ receiver p cls -∗ runtime w None -∗
      WP call_ptr api p {{ _, receiver p cls ∗ raised_post (set_object model cls None w) }})%I.

  Definition set_object_spec (api : loc) : iProp Σ :=
    (□ ∀ p q cls value w, ⌜class_valid (exceptions model) w cls⌝ -∗
      receiver p cls -∗ live_argument receiver q value -∗ runtime w None -∗
      WP call_pair api p q {{ _, receiver p cls ∗ live_argument receiver q value ∗
        raised_post (set_object model cls value w) }})%I.

  Definition set_string_spec (api : loc) : iProp Σ :=
    (□ ∀ p q cls bytes w, ⌜class_valid (exceptions model) w cls⌝ -∗
      receiver p cls -∗ cstring q bytes -∗ runtime w None -∗
      WP call_pair api p q {{ _, receiver p cls ∗ cstring q bytes ∗
        raised_post (set_string model cls bytes w) }})%I.

  Definition builtin_return kind v :=
    match kind with
    | BadArgument => val_to_Z v i32 = Some 0
    | NoMemory => val_to_loc v = Some NULL_loc
    | BadInternalCall => True
    end.

  Definition builtin_spec kind (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) []
      {{ v, ⌜builtin_return kind v⌝ ∗ raised_post (set_builtin model kind w) }})%I.

  Variable view : exception_view W O E.

  (* ExceptionMatches requires a pending exception. Neither test consumes it. *)
  Definition matches_spec (api : loc) : iProp Σ :=
    (□ ∀ p target classes w e, ⌜targets view w target classes⌝ -∗
      receiver p target -∗ runtime w (Some e) -∗ WP call_ptr api p
      {{ v, receiver p target ∗
        ⌜val_to_Z v i32 = Some (bool_code (accepts view w (class_of view w e) classes))⌝ ∗
        runtime w (Some e) }})%I.

  Definition given_matches_spec (api : loc) : iProp Σ :=
    (□ ∀ p q obj cls target classes w err,
      ⌜given_class view w obj cls⌝ -∗ ⌜targets view w target classes⌝ -∗
      receiver p obj -∗ receiver q target -∗ runtime w err -∗ WP call_pair api p q
      {{ v, receiver p obj ∗ receiver q target ∗
        ⌜val_to_Z v i32 = Some (bool_code (accepts view w cls classes))⌝ ∗ runtime w err }})%I.
End Errors.
