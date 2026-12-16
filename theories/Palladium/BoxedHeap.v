From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Tracing Collection CodeNames.
From SnakeEyes.Iris Require Import Allocation.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph.

(* These three private roots keep the cache and the two error objects
   alive. They never retain callable 5, even indirectly. *)
Definition integer_reserve := [17;18;19].
Definition integer_heap w :=
  <[17 := Some (global_plain [])]> (<[18 := Some (global_plain [])]>
    (<[19 := Some (global_plain [])]> (binding_heap w))).

Lemma integer_closed w : heap_closed (integer_heap w).
Proof.
  apply heap_allocate; [|done|by apply initial_record_valid; [exists global_meta, []|]].
  apply heap_allocate; [|done|by apply initial_record_valid; [exists global_meta, []|]].
  apply heap_allocate; [apply binding_closed|done|].
  by apply initial_record_valid; [exists global_meta, []|].
Qed.

Lemma integer_tables w :
  code_table (integer_heap w) 9 0 16 (name_ids target_names) ∧
  code_table (integer_heap w) 4 0 15 (name_ids trigger_names).
Proof.
  split; [by exists (global_plain [16]), (global_names [12])|
    by exists (global_plain [15]), (global_names [13])].
Qed.

Lemma integer_change w :
  <[11 := Some (put_attribute (global_namespace w) target_key 8)]> (integer_heap w) =
    integer_heap EchoInstalled.
Proof.
  by rewrite /integer_heap (insert_insert_ne _ 11 17) // (insert_insert_ne _ 11 18) //
    (insert_insert_ne _ 11 19) // binding_change.
Qed.

Lemma integer_live_target w : live (integer_heap w) (selected_target w).
Proof. apply live_insert, live_insert, live_insert, binding_live_target. Qed.

Lemma integer_unlinked x d : object_at (integer_heap EchoInstalled) x d -> ¬strong_edge d 5.
Proof.
  rewrite /object_at /integer_heap. intros Hx.
  rewrite lookup_insert_Some in Hx. destruct Hx as [[_ [= <-]]|[_ Hx]].
  2: rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]].
  3: rewrite lookup_insert_Some in Hx; destruct Hx as [[_ [= <-]]|[_ Hx]].
  4: by eapply picker_unlinked.
  all: rewrite -children_exact -bool_decide_eq_false; reflexivity.
Qed.

Lemma length_sweep rs :
  rooted (integer_heap EchoInstalled) rs ->
  (live (sweep (integer_heap EchoInstalled) rs) 5 <-> 5 ∈ rs).
Proof.
  intros Hr. rewrite sweep_live //; last apply integer_closed.
  split; last by constructor.
  intros Hreach. inversion Hreach; subst; first done.
  exfalso. by eapply integer_unlinked.
Qed.
