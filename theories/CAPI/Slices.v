From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices.
From SnakeEyes.CAPI Require Import Ternary Reference Status Sequence.

Definition slice_args (p : loc) (i j : val) := [val_of_loc p; i; j].
Definition slice_set_args p i j (q : loc) := slice_args p i j ++ [val_of_loc q].

Section Slices.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : slice_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition slice_new_post p q r start stop step w v : iProp Σ :=
    (live_argument receiver p start ∗ live_argument receiver q stop ∗ live_argument receiver r step ∗
      ∃ out after, ⌜create model start stop step w out after⌝ ∗ new_ref_result runtime owned_ref out after v)%I.

  Definition slice_new_spec (api : loc) : iProp Σ :=
    (□ ∀ p q r start stop step w,
      live_argument receiver p start -∗ live_argument receiver q stop -∗ live_argument receiver r step -∗
      runtime w None -∗ WP call_three api p (val_of_loc q) r
        {{ slice_new_post p q r start stop step w }})%I.

  Definition slice_get_spec kind (api : loc) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ ⌜allowed model kind w x⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_args p i j)
        {{ sequence_result runtime receiver owned_ref p x (slice_get model kind x start stop w) }})%I.

  Definition splice_post (concrete : bool) p x start stop input w v : iProp Σ :=
    let action := if concrete then list_splice model else assign_slice model in
    (receiver p x ∗ ∃ out after, ⌜action x start stop input w out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition slice_del_spec (api : loc) : iProp Σ :=
    (□ ∀ p i j x start stop w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ receiver p x -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_args p i j) {{ splice_post false p x start stop None w }})%I.

  Definition slice_set_spec (concrete : bool) (api : loc) : iProp Σ :=
    (□ ∀ p i j q x start stop input w, ⌜val_to_Z i ssize_t = Some start⌝ -∗
      ⌜val_to_Z j ssize_t = Some stop⌝ -∗ ⌜concrete = true -> typed model ListPayload w x⌝ -∗
      receiver p x -∗ live_argument receiver q input -∗ runtime w None -∗
      WP Call (Val api) (Val <$> slice_set_args p i j q)
        {{ v, live_argument receiver q input ∗ splice_post concrete p x start stop input w v }})%I.
End Slices.
