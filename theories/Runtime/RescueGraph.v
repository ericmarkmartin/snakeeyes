From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Collection Tracing LastRoot Weakrefs WeakStorage
  WeakFrame CacheScene ImportScene ByteLifetime ImportRescue.

(* The mapping and weak reference are both externally rooted. An
   additional ordinary root holds the decoded key for the finalizer.
   Publication transfers it and a promoted target into the mapping.
   The key and value are two distinct edge occurrences. *)
Definition table : gmultiset nat := {[+ primary +]}.
Definition borrowed := table ⊎ {[+ name +]}.
Definition stable := table ⊎ {[+ observer +]}.
Definition table_data xs := ObjectRecord 0 Objects.Ordinary ∅ xs.
Definition data := table_data [].
Definition key_data := table_data [name].
Definition pair_data := table_data [name;transient].
Definition table_with xs :=
  WeakWorld (<[primary := Some (table_data xs)]> (weak_heap watched)) (links watched).
Definition key_only := table_with [name].
Definition linked := table_with [name;transient].

Lemma key_record : object_at (weak_heap key_only) primary key_data.
Proof. by vm_compute. Qed.
Lemma pair_record : object_at (weak_heap linked) primary pair_data.
Proof. by vm_compute. Qed.
Lemma key_prior : unlink key_only primary key_data [] [] = watched.
Proof. by vm_compute. Qed.
Lemma pair_prior : unlink linked primary pair_data [name] [] = key_only.
Proof. by vm_compute. Qed.

Lemma live_more x : live pool x -> live (weak_heap linked) x.
Proof.
  intros H. apply live_insert. by apply live_insert.
Qed.
Lemma before_install : last_root (weak_heap watched) (stable ⊎ {[+ name +]}) transient = true.
Proof. by vm_compute. Qed.
Lemma strong_link : strong_edge pair_data transient.
Proof. right. right. left. by rewrite /= !elem_of_cons; auto. Qed.
Lemma retained : last_root (weak_heap linked) stable transient = false.
Proof.
  apply (edge_keeps_live _ _ _ primary pair_data pair_record).
  exact strong_link.
Qed.
Lemma evicted : last_root (weak_heap watched) stable transient = true.
Proof. by vm_compute. Qed.
Lemma probe : weak_target (weak_heap linked) transient = Some transient.
Proof. by vm_compute. Qed.
Lemma rooted_mapping : reaches (weak_heap linked) stable primary.
Proof. constructor. unfold stable,table. multiset_solver. Qed.

(* Ordinary cache references suffice to keep the target reachable
   without owning a separate result handle. *)
Theorem reachable : reaches (weak_heap linked) stable transient.
Proof.
  eapply ReachEdge; [exact rooted_mapping|exact pair_record|exact strong_link].
Qed.
