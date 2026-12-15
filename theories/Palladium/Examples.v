From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage CheckGraph Result.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Contract Size.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing Sequences
  Length Callbacks Initialization.

(* 0 is the metaclass, 1 the sequence base class, 2 its subclass,
   3 the receiver, 4 the repeated item and 5 the reserved exception.
   The unrelated object 6 is unreachable, so a sweep can retire it. *)
Definition receiver_header := SequenceHeader 2 ∅ [].
Definition receiver_items := [4;4].
Definition starting_heap family : object_heap nat :=
  let meta := Some (ObjectRecord 0 (ClassBases []) ∅ []) in
  let subclass := Some (ObjectRecord 0 (ClassBases [1]) ∅ []) in
  let receiver := Some (sequence_record receiver_header (Published family receiver_items)) in
  let item := Some (ObjectRecord 0 Ordinary ∅ []) in
  {[0 := meta; 1 := meta; 2 := subclass; 3 := receiver; 4 := item; 5 := item; 6 := item]}.

Definition initial_state family :=
  sequence_start (starting_heap family) 3 receiver_header family receiver_items.
Definition example_model := sequence_model 100%Z 5.
Definition exampleΣ : gFunctors :=
  #[invΣ; sequencesΣ nat; ghost_varΣ (machine_state (sequence_state nat) nat)].

Definition state_safe family body
    (φ : outcome nat -> machine_state (sequence_state nat) nat -> Prop) :=
  adequate (Λ := palladium example_model) NotStuck
    (Running [3] body) (initial_state family,None) φ.

Definition safe_code family body (φ : outcome nat -> Prop) :=
  state_safe family body (λ out _, φ out).

Definition example_safe family f := safe_code family (alias_then_length f).

Lemma derive_state_safety family body
    (Q : object_names -> gname -> postcondition exampleΣ (sequence_state nat) nat) φ :
  (∀ γ η δ, typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header family receiver_items (Some StoredLength))
    body (Q γ η)) ->
  (∀ γ η after out,
    graph_runtime objects γ id (sequence_extra 5 γ η) after (pending_error out) -∗
    Q γ η after out -∗ ⌜φ out (after,pending_error out)⌝) ->
  state_safe family body φ.
Proof.
  intros Htyped Hpost.
  apply (sequence_state_adequacy 100%Z 5 (starting_heap family) 3 receiver_header family
    receiver_items exampleΣ body Q φ); [ | | |exact Htyped|exact Hpost].
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
Qed.

Lemma derive_code_safety family body φ :
  (∀ γ η δ, typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header family receiver_items (Some StoredLength))
    body (observed φ)) ->
  safe_code family body φ.
Proof.
  intros Htyped. eapply derive_state_safety with (Q := λ _ _, observed φ); first exact Htyped.
  by iIntros (γ η after out) "_ $".
Qed.

Lemma derive_safety family f φ :
  (∀ γ η δ, typed (Σ := exampleΣ) example_model γ δ objects (sequence_extra 5 γ η)
    (initial γ η 3 receiver_header family receiver_items (Some StoredLength))
    (alias_then_length f) (observed φ)) ->
  example_safe family f φ.
Proof. apply derive_code_safety. Qed.

Example immutable_payload :
  example_safe TuplePayload Keep (λ r, r = Returned 2%Z).
Proof. apply derive_safety. intros γ η δ. apply preserved_slot. done. Qed.

Example tuple_subclass_override :
  example_safe TuplePayload (Install (Override 7)) (λ r, r = Returned 7%Z).
Proof. apply derive_safety. intros γ η δ. apply (replaced_slot _ _ _ _ _ _ _ _ 7). done. Qed.

Example opaque_length_dispatch :
  example_safe TuplePayload Reconfigure (bounded 100%Z).
Proof. apply derive_safety. intros γ η δ. apply unknown_slot. Qed.

Example mutable_list_alias :
  example_safe ListPayload AppendSelf (λ r, r = Returned 3%Z).
Proof. apply derive_safety. intros γ η δ. apply append_alias. done. Qed.

Example failed_callback :
  example_safe TuplePayload AbortCall (λ r, r = Raised 5).
Proof. apply derive_safety. intros γ η δ. apply abort_alias. Qed.
