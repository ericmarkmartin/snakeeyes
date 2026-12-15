From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Slices GraphCollection
  GraphCollectionAPI GraphCopy GraphSlice GraphCollectionExample.
From SnakeEyes.Iris Require Import GraphListExample GraphSliceExample.
From SnakeEyes.CAPI Require Import Indexed Slices Reference.
From SnakeEyes.Examples.Sequence Require Import Code Proof.

Section Read.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Local Notation state := (queue_state Id).
  Variable base : slice_model state Id Id.
  Local Notation m := (GraphSlice.model cfg empty base).
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  (* Retain the receiver separately even if its logical identity is
     also returned. The optional_ref inside new_ref_result is fresh. *)
  Lemma wp_read k client api p i j x start stop w xs :
    val_to_Z i ssize_t = Some start -> val_to_Z j ssize_t = Some stop ->
    cached cfg empty w -> contents (storage cfg) k w x = Some xs ->
    let reply := GraphCopy.perform cfg w (command cfg empty k w x xs start stop) in
    fntbl_entry client (get_client (PayloadSlice k) api) -∗
    slice_get_spec m runtime receiver owned (PayloadSlice k) api -∗
    receiver p x -∗ runtime w None -∗ WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p x ∗ new_ref_result runtime owned reply.1 reply.2 v }}.
  Proof.
    intros Hi Hj Hcache Hxs reply. iIntros "Hfn Hapi Hp Hw".
    have Htyped : allowed m (PayloadSlice k) w x by exists xs.
    iPoseProof (wp_slice_get_client m runtime receiver owned (PayloadSlice k)
      client api p i j x start stop w Hi Hj Htyped with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "H".
    apply (computed cfg empty base k w x xs start stop _ _ Hcache Hxs) in Hstep.
    change ((out,after) = reply) in Hstep. by rewrite -Hstep.
  Qed.
End Read.

Section Instances.
  Context `{!refinedcG Σ}.
  Local Open Scope nat_scope.
  Local Notation state := (queue_state nat).
  Variable base : slice_model state nat nat.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation tuple_api := (slice_get_spec (GraphSlice.model GraphCollectionExample.cfg cache base)
    runtime receiver owned (PayloadSlice TuplePayload)).
  Local Notation list_api := (slice_get_spec (GraphSlice.model config None base)
    runtime receiver owned (PayloadSlice ListPayload)).

  Lemma wp_whole client api p i j :
    val_to_Z i ssize_t = Some (-1)%Z -> val_to_Z j ssize_t = Some 3%Z ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ tuple_api api -∗
    receiver p 8 -∗ runtime ready None -∗
    WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p 8 ∗ optional_ref owned (Some 8) v ∗ runtime ready None }}.
  Proof.
    intros Hi Hj. exact (wp_read GraphCollectionExample.cfg cache base runtime receiver owned TuplePayload
      client api p i j 8 (-1) 3 ready sample Hi Hj ready_cache eq_refl).
  Qed.

  Lemma wp_cached client api p i j :
    val_to_Z i ssize_t = Some 2%Z -> val_to_Z j ssize_t = Some 1%Z ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ tuple_api api -∗
    receiver p 8 -∗ runtime ready None -∗
    WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p 8 ∗ optional_ref owned (Some 9) v ∗ runtime ready None }}.
  Proof.
    intros Hi Hj. exact (wp_read GraphCollectionExample.cfg cache base runtime receiver owned TuplePayload
      client api p i j 8 2 1 ready sample Hi Hj ready_cache eq_refl).
  Qed.

  Lemma wp_exhausted client api p i j :
    val_to_Z i ssize_t = Some 1%Z -> val_to_Z j ssize_t = Some 3%Z ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ tuple_api api -∗
    receiver p 8 -∗ runtime ready None -∗
    WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p 8 ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime ready (Some 7) }}.
  Proof.
    intros Hi Hj. exact (wp_read GraphCollectionExample.cfg cache base runtime receiver owned TuplePayload
      client api p i j 8 1 3 ready sample Hi Hj ready_cache eq_refl).
  Qed.

  Lemma wp_copy client api p i j :
    val_to_Z i ssize_t = Some (-3)%Z -> val_to_Z j ssize_t = Some 2%Z ->
    fntbl_entry client (impl_client_list_slice api) -∗ list_api api -∗
    receiver p 8 -∗ runtime built None -∗
    WP Call (Val client) (Val <$> slice_args p i j)
      {{ v, receiver p 8 ∗ optional_ref owned (Some 9) v ∗ runtime snapshot None }}.
  Proof.
    intros Hi Hj. exact (wp_read config None base runtime receiver owned ListPayload
      client api p i j 8 (-3) 2 built sample Hi Hj I eq_refl).
  Qed.
End Instances.
