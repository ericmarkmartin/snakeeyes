From iris.algebra Require Import gmultiset.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Palladium Require Import NestedCalls NestedGraph.
From SnakeEyes.CPython Require Import ReferenceCounts.

Local Open Scope nat_scope.

(* The outer frame borrows the relay and outermost thunk. For each
   thunk retain its code object and its two constant operands. The
   deepest thunk holds the sole initial root for object 11. *)
Fixpoint relay_pins (depth i : nat) : list nat :=
  match i with
  | 0 => [thunk_code_id depth 0; 15]
  | S j => thunk_code_id depth (S j) :: 10 :: thunk_id j :: relay_pins depth j
  end.
Definition caller_pins depth :=
  13 :: 14 :: 10 :: thunk_id depth :: relay_pins depth depth.
Definition nested_pins depth : gmultiset nat := list_to_set_disj (11 :: caller_pins depth).

Lemma pin_range depth i :
  i ≤ depth ->
  Forall (λ y, y ≠ 11 ∧ y ≤ 17 + depth + depth) (relay_pins depth i).
Proof.
  induction i as [|i IH]; intros H; cbn [relay_pins]; unfold thunk_code_id, thunk_id.
  - do 2 (constructor; first by cbn; lia). done.
  - do 3 (constructor; first by cbn; lia). apply IH. lia.
Qed.

Lemma caller_range depth :
  Forall (λ y, y ≠ 11 ∧ y ≤ 17 + depth + depth) (caller_pins depth).
Proof.
  unfold caller_pins. do 4 (constructor; first by unfold thunk_id; lia).
  by apply pin_range.
Qed.

Lemma nested_live depth y : y ∈ nested_pins depth -> live (nest_heap depth tt) y.
Proof.
  rewrite /nested_pins elem_of_list_to_set_disj elem_of_cons.
  intros [->|H]; apply nest_live; first lia.
  pose proof (caller_range depth) as Hrange. rewrite Forall_forall in Hrange.
  by apply Hrange.
Qed.

Lemma sole_input depth : multiplicity 11 (nested_pins depth) = 1.
Proof.
  have Hmiss : 11 ∉ (list_to_set_disj (caller_pins depth) : gmultiset nat).
  { rewrite elem_of_list_to_set_disj. pose proof (caller_range depth) as Hrange.
    rewrite Forall_forall in Hrange. intros H. exact (proj1 (Hrange 11 H) eq_refl). }
  rewrite elem_of_multiplicity in Hmiss.
  rewrite /nested_pins list_to_set_disj_cons multiplicity_disj_union multiplicity_singleton_eq.
  lia.
Qed.

Lemma nested_incoming depth : multiplicity 11 (graph_incoming (nest_heap depth tt)) = 0.
Proof.
  have Hmiss : 11 ∉ graph_incoming (nest_heap depth tt).
  { rewrite graph_incoming_spec. intros (x & d & Hx & Hedge).
    have Hd : d = nest_meta ∨ d = nest_object.
    { rewrite /object_at /nest_heap lookup_insert_Some lookup_gset_to_gmap_Some in Hx.
      naive_solver. }
    apply record_edges_spec in Hedge. destruct Hd as [->| ->];
      change (11 ∈ [0]) in Hedge; rewrite elem_of_cons elem_of_nil in Hedge; naive_solver. }
  rewrite elem_of_multiplicity in Hmiss. lia.
Qed.

Lemma initial_nested_count depth :
  external_count (λ _ _, 0) (nest_heap depth tt) 11 + multiplicity 11 (nested_pins depth) = 1.
Proof. by rewrite /external_count nested_incoming sole_input. Qed.
