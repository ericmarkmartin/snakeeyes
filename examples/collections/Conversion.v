From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Collections.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage DictStorage ContainerAllocation
  ContainerPlan DictFactory ProjectedList DictProjection SequenceSnapshot SequenceConversion
  SequenceConversionExample.
From SnakeEyes.Examples.Collections Require Import Computed.

Section Clients.
  Context `{!refinedcG Σ, Countable Id}.
  Variable p : arena Id.
  Variable callbacks : method Id.
  Variable invoke : iterator Id.
  Variable runtime : dictionary_world Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation m := (model p callbacks invoke).
  Local Notation contract c := (collect_spec m runtime receiver owned (operation c)).
  Local Notation run c := (wp_collect_at m runtime receiver owned (operation c)).
  Local Notation failure := (memory_error (factory (layout p))).

  Lemma wp_share c client api q x y w :
    allowed m (operation c) w x -> select p c w x = Share y ->
    fntbl_entry client (collect_client (operation c) api) -∗ contract c api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ optional_ref owned (Some y) v ∗ runtime w None }}.
  Proof.
    intros Hvalid Hroute.
    exact (run c client api q x w _ _ Hvalid (share_at p callbacks invoke c w x y Hroute)).
  Qed.

  Lemma wp_allocate c client api q x w job :
    allowed m (operation c) w x -> select p c w x = Construct job ->
    fntbl_entry client (collect_client (operation c) api) -∗ contract c api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ new_ref_result runtime owned
      (answer (proposal job) failure w x) (after (proposal job) w x) v }}.
  Proof.
    intros Hvalid Hroute.
    exact (run c client api q x w _ _ Hvalid (allocated_at p callbacks invoke c w x job Hroute)).
  Qed.

  Lemma wp_iterator c client api q x w kind out next :
    allowed m (operation c) w x -> select p c w x = Iterate kind ->
    effect_at (invoke kind x) w out next ->
    (forall y, out = Returned y -> exact_array_at (layout p) kind next y = true) ->
    fntbl_entry client (collect_client (operation c) api) -∗ contract c api -∗
    receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ new_ref_result runtime owned out next v }}.
  Proof.
    intros Hvalid Hroute Hactual Hshape.
    exact (run c client api q x w _ _ Hvalid
      (iterator_at p callbacks invoke c w x kind out next Hroute Hactual Hshape)).
  Qed.
End Clients.

Section Subclass.
  Context `{!refinedcG Σ}.
  Variable runtime : dictionary_world nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Local Notation m := (protocol 22%nat).
  Local Notation collect op := (collect_spec m runtime receiver owned op).
  Local Notation run op := (wp_collect_at m runtime receiver owned op).

  Lemma wp_storage client api q :
    fntbl_entry client (impl_client_list_tuple api) -∗ collect ListTuple api -∗
    receiver q 19%nat -∗ runtime special None -∗
    WP call_ptr client q {{ v, receiver q 19%nat ∗ optional_ref owned (Some 22%nat) v ∗
      runtime direct None }}.
  Proof.
    exact (run ListTuple client api q 19%nat special _ _
      (ex_intro _ [12;14]%nat eq_refl) direct_payload).
  Qed.

  Lemma wp_override client api q :
    fntbl_entry client (impl_client_sequence_tuple api) -∗ collect SequenceTuple api -∗
    receiver q 19%nat -∗ runtime special None -∗
    WP call_ptr client q {{ v, receiver q 19%nat ∗ optional_ref owned (Some 22%nat) v ∗
      runtime custom None }}.
  Proof. exact (run SequenceTuple client api q 19%nat special _ _ I subclass_tuple). Qed.

  Lemma wp_exhausted client api q :
    fntbl_entry client (impl_client_sequence_list api) -∗ collect SequenceList api -∗
    receiver q 22%nat -∗ runtime converted None -∗
    WP call_ptr client q {{ v, receiver q 22%nat ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime converted (Some 15%nat) }}.
  Proof. exact (run SequenceList client api q 22%nat converted _ _ I no_capacity). Qed.
End Subclass.
