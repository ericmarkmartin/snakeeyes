From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Collections.
From SnakeEyes.CAPI Require Import Unary Reference.

Section Collections.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : collection_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition collect_spec op (api : loc) : iProp Σ :=
    (□ ∀ p obj w, ⌜allowed model op w obj⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p obj ∗ object_post runtime owned_ref (collect_call model op obj w) v }})%I.

  Definition dict_new_spec (api : loc) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ WP Call (Val api) [] {{ object_post runtime owned_ref (dict_new_call model w) }})%I.

  Definition dict_clear_spec (api : loc) : iProp Σ :=
    (□ ∀ p obj w pairs, ⌜entries model w obj = Some pairs⌝ -∗ receiver p obj -∗ runtime w None -∗
      WP call_ptr api p {{ _, receiver p obj ∗ ∃ after,
        ⌜clear_dict model obj w after⌝ ∗ runtime after None }})%I.

  Definition set_new_spec frozen (api : loc) : iProp Σ :=
    (□ ∀ p input w, live_argument receiver p input -∗ runtime w None -∗
      WP call_ptr api p {{ v, live_argument receiver p input ∗
        object_post runtime owned_ref (set_call model frozen input w) v }})%I.
End Collections.
