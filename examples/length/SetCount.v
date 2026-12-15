From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length ContainerSize SetStorage LinearSet SetCount.
From SnakeEyes.CAPI Require Import Size Unary ContainerSize.
From SnakeEyes.Examples.Length Require Import Code Proof.

Section SetCount.
  Context `{!refinedcG Σ, Countable Id}.
  Variable runtime : set_world Id -> option Id -> iProp Σ.
  Variable receive : loc -> Id -> iProp Σ.
  Local Notation view := (sizes (max_int ssize_t) (Id := Id)).

  Lemma wp_stored_count client api p x w :
    registered w x -> cardinal w x <= max_int ssize_t ->
    fntbl_entry client (impl_client_set_size api) -∗
    container_size_spec view runtime receive SetEntries api -∗ receive p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, ⌜val_to_Z v ssize_t = Some (cardinal w x)⌝ ∗
      receive p x ∗ runtime w None }}.
  Proof.
    intros Hreg Hbound. destruct (count_complete _ _ _ Hreg Hbound) as (n & Hn & Hsize).
    rewrite -Hsize. exact (wp_container_client view runtime receive SetEntries client api p x w n Hn).
  Qed.
End SetCount.
