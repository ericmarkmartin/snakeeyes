From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Collection Tracing CheckGraph
  SequenceStorage DictWalk DictStorage GraphExtension GraphProxy KeywordExample.

(* Reuse the keyword dictionary, add a tuple with a subscript operation,
   and allow a separate class with arbitrary user-defined mapping slots.
   Identity 18 is the allocator reserve. *)
Definition config := ProxyConfig 6 18 8 15 (Nat.eqb 17) (λ _, false).
Definition start := set_record initial 19 (Some (ObjectRecord 13 (TupleItems [10]) ∅ [])).
Definition allocated := install config start 14.
Definition edited := put_dictionary allocated 14 header (remove_cell Nat.eqb 11 cells).
Definition final := set_record edited 18 None.
Definition pins := [8;15;14;16;12;19].
Definition roots : gmultiset nat := list_to_set_disj pins.
Definition rest : gmultiset nat := roots ∖ {[+ 14 +]}.
Definition active := rest ⊎ {[+ 18 +]}.

Lemma start_closed : heap_closed (sequence_heap (sequence_part start)).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma inputs_ready : items_live (sequence_part start) pins.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. vm_compute. reflexivity. Qed.

Lemma handles :
  plan config start 14 = Returned 18 /\ plan config start 16 = Returned 18 /\
  plan config start 12 = Raised 8 /\ mapping config start 19 = true /\
  plan config start 19 = Raised 8 /\ plan config allocated 18 = Raised 15 /\
  plan config final 16 = Raised 15.
Proof. vm_compute. by repeat split. Qed.

Lemma visibility :
  rows config allocated 18 = Some [(10,12);(11,14)] /\
  rows config edited 18 = Some [(10,12)] /\ rows config final 18 = None.
Proof. vm_compute. by repeat split. Qed.

Lemma no_source_root : 14 ∉ active.
Proof. rewrite elem_of_multiplicity. vm_compute. lia. Qed.

Lemma free_after_release : 18 ∉ rest ⊎ {[+ 15 +]}.
Proof. rewrite elem_of_multiplicity. vm_compute. lia. Qed.

Lemma removed_source : (roots ⊎ {[+ 18 +]}) ∖ {[+ 14 +]} = active.
Proof. rewrite /active /rest. multiset_solver. Qed.
