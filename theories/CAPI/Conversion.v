From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Conversion.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference.

Section Conversion.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : conversion_model World Object Exception.
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition conversion_post p o (action : api_result Object Exception -> World -> Prop) v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜action out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition conversion_spec op (api : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
      WP call_ptr api p {{ conversion_post p o (convert_call model op o w) }})%I.

  Definition base_spec (api : loc) : iProp Σ :=
    (□ ∀ p i radix o w, ⌜val_to_Z i i32 = Some radix⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ conversion_post p o (base_call model o radix w) }})%I.

  Definition index_size_post p q o err w v : iProp Σ :=
    (receiver p o ∗ live_argument receiver q err ∗ ∃ out after,
      ⌜index_size model (max_int ssize_t) o err w out after⌝ ∗
      let '(n, pending) := encode_result id (-1) out in
      ⌜val_to_Z v ssize_t = Some n⌝ ∗ runtime after pending)%I.

  Definition valid_error w err :=
    match err with None => True | Some cls => exception_class model w cls end.

  Definition index_size_spec (api : loc) : iProp Σ :=
    (□ ∀ p q o err w, ⌜valid_error w err⌝ -∗
      receiver p o -∗ live_argument receiver q err -∗ runtime w None -∗
      WP call_pair api p q {{ index_size_post p q o err w }})%I.
End Conversion.
