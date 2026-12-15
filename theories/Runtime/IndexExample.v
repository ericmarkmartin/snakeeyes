From Stdlib Require Import ssreflect Lia.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphExtension GraphProxy
  KeywordExample ProxyExample Lookup LookupProgram ProxyIndex.

(* Identity 14 is stored in itself at key 11. The proxy is allocated
   at 18. An independent class and instance supply the KeyError reserve. *)
Definition with_class := set_record initial 21 (cls []).
Definition start := set_record with_class 20 (obj 21).
Definition allocated := install config start 14.
Definition edited := put_dictionary allocated 14 header (remove_cell Nat.eqb 11 cells).
Definition retired := set_record edited 18 None.
Definition pins := [8;15;20;14;11].
Definition roots : gmultiset nat := list_to_set_disj pins.
Definition active := (roots ⊎ {[+ 18 +]}) ∖ {[+ 14 +]}.
Definition pinned := active ⊎ {[+ 14 +]}.
Definition script := program config 20.

Lemma start_closed : heap_closed (sequence_heap (sequence_part start)).
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma inputs_ready : items_live (sequence_part start) pins.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. vm_compute. reflexivity. Qed.

Lemma no_direct_root : 14 ∉ active.
Proof. rewrite elem_of_multiplicity. vm_compute. lia. Qed.

Lemma replacement : pinned = roots ⊎ {[+ 18 +]}.
Proof.
  have Hin : 14 ∈ roots by rewrite elem_of_multiplicity; vm_compute; lia.
  rewrite /pinned /active. multiset_solver.
Qed.

Lemma release_ready : 18 ∉ roots ⊎ {[+ 20 +]}.
Proof. rewrite elem_of_multiplicity. vm_compute. lia. Qed.

Lemma alias :
  value_at allocated 14 11 = Some 14 /\
  value_at edited 14 11 = None /\
  GraphProxy.target config edited 18 = Some 14 /\
  GraphProxy.target config retired 18 = None.
Proof. vm_compute. by repeat split. Qed.

Lemma lookup_trace :
  check script Propagate 18 11 (allocated,active) = (Returned true,(allocated,active)) /\
  read script 18 11 (allocated,active) = (Returned 14,(allocated,pinned)) /\
  optional script 18 11 (edited,pinned) = (Returned None,(edited,pinned)) /\
  read script 18 11 (edited,pinned) = (Raised 20,(edited,pinned)).
Proof.
  split.
  - exact (checked config 20 allocated active 18 14 11 Propagate eq_refl eq_refl).
  - split.
    + exact (hit config 20 allocated active 18 14 11 14 eq_refl eq_refl eq_refl).
    + split; first exact (current config 20 edited pinned 18 14 11 eq_refl eq_refl).
      exact (miss config 20 edited pinned 18 14 11 eq_refl eq_refl eq_refl).
Qed.
