From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction.
From SnakeEyes.CAPI Require Import Reference Status Ternary.

Section Construction.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : construction_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  (* Holds the reference and private access to the unfinished container.
     A nonempty tuple requires exclusive ownership until publication. *)
  Variable building : array_kind -> loc -> O -> list (option O) -> iProp Σ.

  Definition create_post kind n w v : iProp Σ :=
    (∃ p out after, ⌜val_to_loc v = Some p⌝ ∗ wp_if_precond p ∗
      ⌜create model kind n w out after⌝ ∗
      match out with
      | Returned obj => ⌜p.2 <> 0⌝ ∗ building kind p obj (vacant n) ∗ runtime after None
      | Raised e => ⌜p = NULL_loc⌝ ∗ runtime after (Some e)
      end)%I.

  Definition create_spec kind (api : loc) : iProp Σ :=
    (□ ∀ v n w, ⌜val_to_Z v ssize_t = Some n⌝ -∗ runtime w None -∗
      WP Call (Val api) [Val v] {{ create_post kind n w }})%I.

  Definition fill_post kind p obj slots n item w v : iProp Σ :=
    (∃ updated out after, ⌜fill model kind obj slots n item w updated out after⌝ ∗
      building kind p obj updated ∗ int_result runtime status_code out after v)%I.

  Definition fill_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p i q obj slots n item w, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      building kind p obj slots -∗ optional_ref owned_ref (Some item) (val_of_loc q) -∗
      runtime w None -∗ WP call_three api p i q {{ fill_post kind p obj slots n item w }})%I.

  (* A logical change of view at the point the container is published.
     No C call, memory-layout assumption, or reference-count test is needed. *)
  Definition publish : iProp Σ :=
    (□ ∀ kind p obj items w err, building kind p obj (Some <$> items) -∗ runtime w err -∗
       ⌜contents (arrays model) kind w obj = Some items⌝ ∗ owned_ref p obj ∗ runtime w err)%I.

  Definition shared_tuple_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q obj n item w, ⌜val_to_Z i ssize_t = Some n⌝ -∗ ⌜tuple_shared model w obj⌝ -∗
      receiver p obj -∗ optional_ref owned_ref (Some item) (val_of_loc q) -∗ runtime w None -∗
      WP call_three api p i q {{ v, receiver p obj ∗ ∃ e after,
        ⌜reject_item model SharedTuple item w e after⌝ ∗
        int_result runtime status_code (Raised e) after v }})%I.
End Construction.
