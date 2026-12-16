From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects ObjectTable Collection Tracing CodeNames.
From SnakeEyes.Palladium Require Import SavedGlobalModel SavedGlobalGraph LazyModel.

(* Add the two Boolean objects to the global rebinding example.
   The first edge of each code record still denotes its co_names tuple.
   Code 9 retains service 3 and code 4 retains the two result objects,
   independently of which bit was configured. Neither retains picker 5. *)
Definition lazy_heap w : object_heap nat :=
  <[9 := Some (global_plain [16;3])]> (<[4 := Some (global_plain [15;17;18])]>
    (<[17 := Some (global_plain [])]> (<[18 := Some (global_plain [])]> (binding_heap w)))).

Lemma lazy_closed w : heap_closed (lazy_heap w).
Proof.
  eapply replace_closed with (old:=global_plain [16]); [|done|done|].
  - eapply replace_closed with (old:=global_plain [15]); [|done|done|].
    + apply heap_allocate; [|done|].
      * apply heap_allocate; [apply binding_closed|done|].
        apply ordinary_valid; [by exists global_meta, []|done].
      * apply ordinary_valid; [by exists global_meta, []|done].
    + apply ordinary_valid; first by exists global_meta, [].
      constructor; first by exists (global_names [13]).
      constructor; first by exists (global_plain []).
      constructor; [by exists (global_plain [])|done].
  - apply ordinary_valid; first by exists global_meta, [].
    constructor; first by exists (global_names [12]).
    constructor; [by exists (global_plain [4;11])|done].
Qed.

Lemma lazy_tables w :
  code_table (lazy_heap w) 9 0 16 (name_ids target_names) ∧
  code_table (lazy_heap w) 4 0 15 (name_ids trigger_names).
Proof.
  split; [by exists (global_plain [16;3]), (global_names [12])|
    by exists (global_plain [15;17;18]), (global_names [13])].
Qed.

Lemma lazy_update w :
  <[11 := Some (put_attribute (global_namespace w) target_key 8)]> (lazy_heap w) =
    lazy_heap EchoInstalled.
Proof.
  by destruct w.
Qed.

Lemma lazy_picker_unlinked x d :
  object_at (lazy_heap EchoInstalled) x d -> ¬ strong_edge d 5.
Proof.
  rewrite /object_at /lazy_heap. intros H.
  do 4 (rewrite lookup_insert_Some in H;
    destruct H as [[_ [= <-]]|[_ H]]; first by rewrite -children_exact -bool_decide_eq_false).
  by eapply picker_unlinked.
Qed.

Lemma lazy_picker_sweep roots :
  rooted (lazy_heap EchoInstalled) roots ->
    (live (sweep (lazy_heap EchoInstalled) roots) 5 <-> 5 ∈ roots).
Proof.
  intros Hr. rewrite sweep_live //; last apply lazy_closed.
  split; last by constructor.
  intros Hreach. inversion Hreach; subst; first done.
  exfalso. by eapply lazy_picker_unlinked.
Qed.
