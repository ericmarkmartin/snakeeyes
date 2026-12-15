From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Exception Errors State.
From SnakeEyes.CAPI Require Import Unary Reference.

Inductive source := Pending | Handled.

Definition call_parts (api a b c : loc) := Call (Val api) [Val a; Val b; Val c].

Section State.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : state_model W O E.
  Let view := exceptions (errors model).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition get_handled_spec (api : loc) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ WP Call (Val api) []
      {{ v, optional_ref owned_ref (instance view <$> handled view w) v ∗ runtime w err }})%I.

  Definition set_handled_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj next w err, ⌜handler_input view w obj next⌝ -∗
      live_argument receiver p obj -∗ runtime w err -∗ WP call_ptr api p
      {{ _, live_argument receiver p obj ∗ ∃ after,
        ⌜change_handler model next w err after⌝ ∗ runtime after err }})%I.

  Definition triple_refs parts a b c : iProp Σ :=
    (optional_ref owned_ref (exc_type parts) (val_of_loc a) ∗
     optional_ref owned_ref (exc_value parts) (val_of_loc b) ∗
     optional_ref owned_ref (exc_trace parts) (val_of_loc c))%I.

  Definition stored_parts (p q r : loc) parts : iProp Σ :=
    (∃ a b c, p ↦ val_of_loc a ∗ q ↦ val_of_loc b ∗ r ↦ val_of_loc c ∗
      triple_refs parts a b c)%I.

  Definition snapshot src w err :=
    match src with Pending => pending_parts view w err | Handled => handled_parts view w end.

  Definition fetch_spec src (api : loc) : iProp Σ :=
    (□ ∀ p q r w err, p ↦|void*| -∗ q ↦|void*| -∗ r ↦|void*| -∗ runtime w err -∗
      WP call_parts api p q r {{ _,
        stored_parts p q r (snapshot src w err) ∗
        runtime w (if src is Pending then None else err) }})%I.

  (* Restore a normalized triple whose type and traceback still agree
     with the saved instance. All three references are transferred. *)
  Definition restore_spec (api : loc) : iProp Σ :=
    (□ ∀ a b c w old saved, triple_refs (pending_parts view w saved) a b c -∗ runtime w old -∗
      WP call_parts api a b c {{ _, ∃ after,
        ⌜clear_effect (release_pending model saved) old w after⌝ ∗ runtime after saved }})%I.

  Definition set_info_spec (api : loc) : iProp Σ :=
    (□ ∀ a b c parts next w err, ⌜handler_input view w (exc_value parts) next⌝ -∗
      triple_refs parts a b c -∗ runtime w err -∗ WP call_parts api a b c
      {{ _, ∃ after, ⌜set_info model parts next w err after⌝ ∗ runtime after err }})%I.

  Definition normalize_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r parts w, ⌜valid_input model w parts⌝ -∗
      stored_parts p q r parts -∗ runtime w None -∗ WP call_parts api p q r
      {{ _, ∃ result after, ⌜normalize_parts model parts w result after⌝ ∗
        stored_parts p q r result ∗ runtime after None }})%I.
End State.
