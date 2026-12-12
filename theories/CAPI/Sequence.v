From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Indexed Ternary Reference Status.

Section Sequence.
  Context `{!refinedcG Σ}.
  Context {World Object Exception : Type}.
  Variable model : sequence_model World Object Exception (max_int ssize_t).
  Variable runtime : World -> option Exception -> iProp Σ.
  Variable receiver owned_ref : loc -> Object -> iProp Σ.

  Definition sequence_read_post p o w n v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜sequence_read model o w n out after⌝ ∗
      new_ref_result runtime owned_ref out after v)%I.

  Definition sequence_get_spec (api : loc) : iProp Σ :=
    (□ ∀ p i o w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ sequence_read_post p o w n }})%I.

  Definition sequence_write_post value p o w n v : iProp Σ :=
    (receiver p o ∗ ∃ out after, ⌜sequence_write model value o w n out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition sequence_set_spec (api : loc) : iProp Σ :=
    (□ ∀ p i q o value w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗
      receiver p o -∗ receiver q value -∗ runtime w None -∗
      WP call_three api p i q {{ v, receiver q value ∗ sequence_write_post (Some value) p o w n v }})%I.

  Definition sequence_delete_spec (api : loc) : iProp Σ :=
    (□ ∀ p i o w n, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p o -∗ runtime w None -∗
      WP call_index api p i {{ sequence_write_post None p o w n }})%I.
End Sequence.

From SnakeEyes.Runtime Require Import Result Sequence Operators.
From SnakeEyes.CAPI Require Import Binary CString.

Section Combine.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : sequence_ops W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition sequence_result p x (action : api_result O E -> W -> Prop) v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜action out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition concat_spec how (api : loc) : iProp Σ :=
    (□ ∀ p q x y w, receiver p x -∗ receiver q y -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver q y ∗
        sequence_result p x (combine_sequence model how x (ConcatWith y) w) v }})%I.

  Definition repeat_spec how (api : loc) : iProp Σ :=
    (□ ∀ p i x n w, ⌜val_to_Z i ssize_t = Some n⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_index api p i {{ sequence_result p x (combine_sequence model how x (RepeatBy n) w) }})%I.

  Definition fast_spec (api : loc) : iProp Σ :=
    (□ ∀ p q x msg w, receiver p x -∗ cstring q msg -∗ runtime w None -∗
      WP call_pair api p q {{ v, cstring q msg ∗ sequence_result p x (fast model x msg w) v }})%I.
End Combine.
