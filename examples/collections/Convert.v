From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Indexed Collections SequenceIterator
  HintExample ArrayDrainExample GraphCollection GraphCollectionAPI GraphCopy GraphConvert
  ConvertIterator GraphCollectionExample.
From SnakeEyes.Iris Require Import GraphSliceExample GraphConvertExample.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Computed.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Local Notation state := (queue_state Id).
  Variable base : collection_model state Id Id.
  Variable runtime : state -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation m := (GraphConvert.model cfg empty base).

  Lemma wp_as_tuple client api p x w xs :
    cached cfg empty w -> contents (storage cfg) ListPayload w x = Some xs ->
    let reply := GraphCopy.perform cfg w (request empty TuplePayload xs) in
    fntbl_entry client (impl_client_list_tuple api) -∗
    collect_spec m runtime receiver owned ListTuple api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned reply.1 reply.2 v }}.
  Proof.
    intros Hcache Hxs reply. apply (wp_collect_at m runtime receiver owned ListTuple
      client api p x w reply.1 reply.2); first by exists xs.
    intros out after. rewrite (GraphConvert.computed cfg empty base ListTuple w x _ _ _
      Hcache (list_tuple cfg empty base w x xs Hxs)).
    change ((out,after) = reply <-> out = reply.1 /\ after = reply.2).
    destruct reply. split; [by intros [= -> ->]|by intros [-> ->]].
  Qed.

  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Local Notation cv := (ConvertIterator.model cfg empty f n refusal base).
  Local Notation op k := (sequence_op k).

  Lemma wp_convert k client api p x w :
    cached cfg empty w -> let reply := compute cfg empty f n refusal base k x w in
    fntbl_entry client (collect_client (op k) api) -∗
    collect_spec cv runtime receiver owned (op k) api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned reply.1 reply.2 v }}.
  Proof.
    intros Hcache reply.
    exact (wp_collect_at cv runtime receiver owned (op k) client api p x w
      reply.1 reply.2 ltac:(by destruct k)
      (ConvertIterator.computed cfg empty f n refusal base k x w Hcache)).
  Qed.
End Clients.

Section Instances.
  Context `{!refinedcG Σ}.
  Local Open Scope nat_scope.
  Local Notation state := (queue_state nat).
  Local Notation here := GraphCollectionExample.cfg.
  Variable base : collection_model state nat nat.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation cv := (ConvertIterator.model here None Available one reject base).

  Lemma wp_list_copy client api p :
    fntbl_entry client (impl_client_sequence_list api) -∗
    collect_spec cv runtime receiver owned SequenceList api -∗
    receiver p 8 -∗ runtime original None -∗ WP call_ptr client p
      {{ v, receiver p 8 ∗ optional_ref owned (Some 9) v ∗ runtime twin None }}.
  Proof.
    exact (wp_convert here None base runtime receiver owned Available one reject
      ListPayload client api p 8 original I).
  Qed.

  Lemma wp_tuple_copy client api p :
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    collect_spec cv runtime receiver owned SequenceTuple api -∗
    receiver p 8 -∗ runtime as_list None -∗ WP call_ptr client p
      {{ v, receiver p 8 ∗ optional_ref owned (Some 9) v ∗ runtime both None }}.
  Proof.
    exact (wp_convert here None base runtime receiver owned Available one reject
      TuplePayload client api p 8 as_list I).
  Qed.

  Lemma wp_direct_copy client api p :
    fntbl_entry client (impl_client_list_tuple api) -∗
    collect_spec cv runtime receiver owned ListTuple api -∗
    receiver p 8 -∗ runtime as_list None -∗ WP call_ptr client p
      {{ v, receiver p 8 ∗ optional_ref owned (Some 9) v ∗ runtime both None }}.
  Proof.
    exact (wp_as_tuple here None (from_queue here None Available one reject base)
      runtime receiver owned client api p 8 as_list sample I eq_refl).
  Qed.

  Lemma wp_exhausted_stream client api p :
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    collect_spec (ConvertIterator.model here cache Available zero reject base)
      runtime receiver owned SequenceTuple api -∗
    receiver p 4 -∗ runtime drained None -∗ WP call_ptr client p
      {{ v, receiver p 4 ∗ optional_ref owned (Some 9) v ∗ runtime drained None }}.
  Proof.
    exact (wp_convert here cache base runtime receiver owned Available zero reject
      TuplePayload client api p 4 drained empty_cache).
  Qed.
End Instances.
