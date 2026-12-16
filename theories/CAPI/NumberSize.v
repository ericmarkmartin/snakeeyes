From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IndexedInteger Conversion
  NumberSize NumberSizeProjection.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Iris.NumberSize.
From SnakeEyes.CAPI Require Import Binary ScalarKey Reference Conversion.

Section NumberSize.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable allowed : W -> O -> Prop.
  Local Notation valid := (Iris.NumberSize.valid allowed).
  Local Notation key := (live_argument receiver).
  Local Notation operation := (number_size m policy).

  Definition number_post := scalar_key_post runtime receiver key ssize_t id (-1) operation.

  Definition number_spec api :=
    Iris.NumberSize.size_spec m policy runtime receiver key allowed (size_entry api).

  Theorem number_equiv api :
    number_spec api ⊣⊢
    (□ ∀ p q x err w, ⌜valid w x err⌝ -∗ receiver p x -∗ key q err -∗ runtime w None -∗
      WP call_pair api p q {{ number_post p q x err w }})%I.
  Proof.
    symmetry. exact (scalar_keyed_equiv runtime receiver key valid ssize_t id (-1)
      operation api).
  Qed.

  Lemma wp_number_known api p q x err w out after :
    valid w x err -> effect_at (operation x err) w out after ->
    number_spec api -∗ receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair api p q {{ v, ⌜val_to_Z v ssize_t = Some (encode_result id (-1) out).1⌝ ∗
      receiver p x ∗ key q err ∗ runtime after (pending out) }}.
  Proof.
    intros Hvalid Hknown. apply (wp_scalar_key_known runtime receiver key valid ssize_t
      id (-1) operation api p q x err w out after Hvalid).
    intros r last. apply Hknown.
  Qed.
End NumberSize.

Section Compatibility.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable policy : overflow_policy W O E.
  Variable old : conversion_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation key := (live_argument receiver).
  Local Notation operation := (number_size m policy).
  Local Notation valid := (Iris.NumberSize.valid (exception_class old)).
  Local Notation contract := (number_spec m policy runtime receiver (exception_class old)).

  (* At a single call the receiver, class and world are known. The
     caller need only relate the two models there. *)
  Lemma wp_number_compatible api p q x err w :
    valid_error old w err ->
    shared_index m old x w -> covers_large m policy old x err w ->
    contract api -∗ receiver p x -∗ key q err -∗ runtime w None -∗
    WP call_pair api p q {{ index_size_post old runtime receiver p q x err w }}.
  Proof.
    intros Hvalid Hshare Hcover.
    exact (wp_scalar_key_as runtime receiver key valid ssize_t id (-1) operation
      (index_size old (max_int ssize_t)) api p q x err w Hvalid
      (proj2 (projection_iff m policy old x err w Hshare) Hcover)).
  Qed.

  Theorem number_refines api :
    (forall x err w, valid_error old w err ->
      shared_index m old x w /\ covers_large m policy old x err w) ->
    contract api -∗ index_size_spec old runtime receiver api.
  Proof.
    intros Hrefine. rewrite index_size_spec_equiv.
    exact (Iris.NumberSize.size_refines m policy old runtime receiver key (size_entry api)
      Hrefine).
  Qed.
End Compatibility.
