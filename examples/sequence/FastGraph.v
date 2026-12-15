From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Indexed Collections Sequence
  HintExample ArrayDrainExample GraphCollection GraphFast GraphCollectionExample.
From SnakeEyes.Iris Require Import Temporary GraphConvertExample.
From SnakeEyes.CAPI Require Import Binary CString Reference Sequence.
From SnakeEyes.Examples.Sequence Require Import Code Proof Repeated.

Section Cases.
  Context `{!refinedcG Σ}.
  Local Open Scope nat_scope.
  Local Notation state := (queue_state nat).
  Variable base : collection_model state nat nat.
  Variable seq : sequence_ops state nat nat.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable release : nat -> option nat -> state -> state -> Prop.
  Local Notation cv f := (GraphFast.model errors None f one reject classify describe base seq).
  Local Notation prediction f :=
    (GraphFast.computed errors None f one reject classify describe base seq).

  (* Only the successful case requires information about the drop. *)
  Lemma wp_fast_stream client api drop p q :
    (forall after, release 8 None as_list after <-> after = as_list) ->
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec (cv Available) runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p 4 -∗ cstring q [65%Z] -∗ runtime incoming None -∗
    WP call_pair client p q {{ v, receiver p 4 ∗ cstring q [65%Z] ∗
      optional_ref owned (Some 8) v ∗ runtime as_list None }}.
  Proof.
    intros Hdrop.
    exact (wp_fast_twice_at (cv Available) runtime receiver owned release client api drop
      p q 4 [65%Z] incoming (Returned 8) as_list as_list
      (prediction Available 4 [65%Z] incoming) Hdrop).
  Qed.

  Lemma wp_fast_replaced client api drop p q :
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec (cv Available) runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p 5 -∗ cstring q [65%Z] -∗ runtime incoming None -∗
    WP call_pair client p q {{ v, receiver p 5 ∗ cstring q [65%Z] ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime incoming (Some 7) }}.
  Proof.
    exact (wp_fast_twice_at (cv Available) runtime receiver owned release client api drop
      p q 5 [65%Z] incoming (Raised 7) incoming incoming
      (prediction Available 5 [65%Z] incoming) eq_refl).
  Qed.

  Lemma wp_fast_preserved client api drop p q :
    fntbl_entry client (impl_client_fast_twice api drop) -∗
    fast_spec (cv EndError) runtime receiver owned api -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    receiver p 4 -∗ cstring q [65%Z] -∗ runtime incoming None -∗
    WP call_pair client p q {{ v, receiver p 4 ∗ cstring q [65%Z] ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime interrupted (Some 6) }}.
  Proof.
    exact (wp_fast_twice_at (cv EndError) runtime receiver owned release client api drop
      p q 4 [65%Z] incoming (Raised 6) interrupted interrupted
      (prediction EndError 4 [65%Z] incoming) eq_refl).
  Qed.
End Cases.
