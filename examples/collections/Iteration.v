From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Indexed Collections
  LengthHint HintExample SequenceIterator IteratorProgram SequenceIteratorExample.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof Computed.

Section Clients.
  Context `{!refinedcG Σ} {W O M E : Type} {maximum : Z}.
  Variable m : sequence_iterator W O M E maximum.
  Variable base : collection_model W O E.
  Variable use : W -> O -> bool.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation profile := (SequenceIterator.model m base use).

  Lemma wp_iterate kind client api q src w out next :
    routed base use kind w src ->
    effect_at (collect_iterator m kind src) w out next ->
    (forall y, out = Returned y -> exact_array base kind next y = true) ->
    fntbl_entry client (collect_client (sequence_op kind) api) -∗
    collect_spec profile runtime receiver owned (sequence_op kind) api -∗
    receiver q src -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q src ∗ new_ref_result runtime owned out next v }}.
  Proof.
    intros Hroute Hstep Hshape.
    exact (wp_collect_at profile runtime receiver owned (sequence_op kind) client api q
      src w out next ltac:(by destruct kind)
      (iterator_at m base use kind src w out next Hroute Hstep Hshape)).
  Qed.
End Clients.

Section Cases.
  Context `{!refinedcG Σ}.
  Variable base : collection_model world obj obj.
  Variable runtime : world -> option obj -> iProp Σ.
  Variable receiver owned : loc -> obj -> iProp Σ.
  Local Notation custom := (λ _ : world, λ _ : obj, true).
  Local Notation behavior phase r := (IteratorProgram.model (plan phase r)).
  Local Notation profile phase r := (SequenceIterator.model (behavior phase r) base custom).
  Local Notation contract phase r := (collect_spec (profile phase r) runtime receiver owned).
  Local Notation run phase r k := (wp_iterate (behavior phase r) base custom runtime receiver owned k).

  Lemma wp_list_alias client api q :
    fntbl_entry client (impl_client_sequence_list api) -∗
    contract Self Alias SequenceList api -∗ receiver q Source -∗ runtime [] None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime [Release Target (Some TypeFault); Release Source (Some TypeFault);
        Release Source (Some TypeFault); Report TypeFault; Release Source None;
        Invoke; HintExample.Lookup; Open; Reserve] (Some TypeFault) }}.
  Proof.
    exact (run Self Alias ListPayload client api q Source [] _ _ eq_refl
      (known_iteration Self Alias ListPayload) ltac:(by intros y Hbad; discriminate)).
  Qed.

  Lemma wp_tuple_failure client api q :
    routed base custom TuplePayload [] Source ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗
    contract ServiceFails Missing SequenceTuple api -∗ receiver q Source -∗ runtime [] None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime [Release Iterator (Some Other); Release Target (Some Other);
        Consume 10; Reserve; HintExample.Lookup; Open] (Some Other) }}.
  Proof.
    intros Hroute.
    exact (run ServiceFails Missing TuplePayload client api q Source [] _ _ Hroute
      (known_iteration ServiceFails Missing TuplePayload) ltac:(by intros y Hbad; discriminate)).
  Qed.

  Definition filled := [Release Iterator None; Consume 2; Release Value None;
    Release Method None; Invoke; HintExample.Lookup; Clear TypeFault; Measure; Open; Reserve].

  Lemma wp_list_reentry client api q :
    exact_array base ListPayload filled Target = true ->
    fntbl_entry client (impl_client_sequence_list api) -∗
    contract Succeeds Reentered SequenceList api -∗ receiver q Source -∗ runtime [] None -∗
    WP call_ptr client q {{ v, receiver q Source ∗ optional_ref owned (Some Target) v ∗
      runtime filled None }}.
  Proof.
    intros Hshape.
    exact (run Succeeds Reentered ListPayload client api q Source [] _ _ eq_refl
      (known_iteration Succeeds Reentered ListPayload) ltac:(by intros y [= <-])).
  Qed.
End Cases.
