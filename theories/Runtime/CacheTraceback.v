From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Collection Tracing CheckGraph LastRoot
  EdgeTransfer Weakrefs WeakStorage WeakHandoff WeakFrame.
Require SnakeEyes.Runtime.CacheScene SnakeEyes.Runtime.CachePairScene.

(* A slice of the graph at the final C release following a KeyError.
   The ordinary key and mapping roots coexist with the error indicator
   and the observer's weak reference. The table has already evicted
   the module. The error still points to its traceback and frame. *)
Definition module_id := CacheScene.replacement.
Definition error_id := CacheScene.key_error.
Definition observer := 18.
Definition trace := 19.
Definition frame := 20.
Definition marker := 21.
Definition record (edges : list nat) := ObjectRecord 0 Ordinary ∅ edges.
Definition plain := record [].

Definition roots : gmultiset nat :=
  {[+ CacheScene.primary +]} ⊎ {[+ CachePairScene.key +]}.
Definition raised := roots ⊎ {[+ error_id +]}.
Definition retained := raised ⊎ {[+ observer +]}.

Definition installed xs : object_heap nat :=
  <[error_id := Some (record [trace])]>
    (<[trace := Some (record [frame])]>
      (<[frame := Some (record xs)]>
        (<[marker := Some plain]> CacheScene.pool))).

Definition written xs :=
  register_weak (WeakWorld (installed xs) ∅) observer 0 WeakRef module_id None.

Definition tail (duplicate : bool) := if duplicate then [module_id] else [].
Definition locals duplicate := module_id :: marker :: tail duplicate.
Definition saved duplicate := written (locals duplicate).

Definition pop w x rest := unlink w frame (record (x :: rest)) [] rest.
Definition moved dupe := pop (saved dupe) module_id (marker :: tail dupe).
Definition cleared (dupe : bool) :=
  if dupe then moved dupe else expire (moved dupe) module_id.

(* The marker's finalizer runs after its own slot has been cleared.
   It can see the unprocessed second alias if one remains. *)
Definition during dupe := pop (cleared dupe) marker (tail dupe).
Definition active := retained ⊎ {[+ marker +]}.
Definition observed (dupe : bool) := if dupe then Some module_id else None.
Definition seen dupe := expire (during dupe) marker.
Definition last_alias := pop (seen true) module_id [].
Definition finished (dupe : bool) :=
  if dupe then expire last_alias module_id else seen false.

Lemma installed_closed dupe : heap_closed (installed (locals dupe)).
Proof. apply check_closed_exact. destruct dupe; by vm_compute. Qed.

Lemma initialized dupe : rooted (installed (locals dupe)) (raised ⊎ {[+ module_id +]}).
Proof.
  intros x. rewrite /raised /roots !gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton.
  intros [[[-> | ->] | ->] | ->]; apply check_live_exact; destruct dupe; by vm_compute.
Qed.

Lemma through_error dupe :
  reaches (weak_heap (saved dupe)) retained frame.
Proof.
  eapply ReachEdge with (x:=trace) (d:=record [frame]).
  - eapply ReachEdge with (x:=error_id) (d:=record [trace]).
    + apply ReachRoot. by rewrite /retained /raised !gmultiset_elem_of_disj_union
        !gmultiset_elem_of_singleton; naive_solver.
    + done.
    + right. right. left. by constructor.
  - done.
  - right. right. left. by constructor.
Qed.

Lemma held_by_frame dupe :
  reaches (weak_heap (saved dupe)) retained module_id.
Proof.
  eapply ReachEdge with (d:=record (locals dupe)); first exact (through_error dupe).
  - done.
  - right. right. left. apply elem_of_cons. by left.
Qed.

Lemma no_module_root : module_id ∉ retained.
Proof.
  rewrite /retained /raised /roots !gmultiset_elem_of_disj_union
    !gmultiset_elem_of_singleton. unfold module_id, CacheScene.replacement.
  intros [[[Hp|Hk]|He]|Ho]; discriminate.
Qed.

Lemma before_clear dupe rs :
  last_root (weak_heap (saved dupe)) rs module_id = false.
Proof.
  eapply edge_keeps_live with (y:=frame) (d:=record (locals dupe)); first done.
  right. right. left. apply elem_of_cons. by left.
Qed.

Lemma first_slot dupe :
  last_root (weak_heap (moved dupe)) retained module_id = negb dupe.
Proof.
  destruct dupe; last by vm_compute.
  apply (duplicate_remains _ _ _ [] [marker;module_id]).
  by apply elem_of_cons; right; constructor.
Qed.

Lemma during_read dupe :
  weak_target (weak_heap (during dupe)) module_id = observed dupe.
Proof. by destruct dupe. Qed.

Lemma during_kept dupe :
  live (weak_heap (during dupe)) module_id ->
  last_root (weak_heap (during dupe)) active module_id = false.
Proof.
  destruct dupe; first by vm_compute.
  intros [d Hd]. by discriminate.
Qed.

Lemma marker_done dupe : last_root (weak_heap (during dupe)) retained marker = true.
Proof. destruct dupe; by vm_compute. Qed.

Lemma alias_done : last_root (weak_heap last_alias) retained module_id = true.
Proof. by vm_compute. Qed.

Lemma retired_target dupe : weak_target (weak_heap (finished dupe)) module_id = None.
Proof. by destruct dupe. Qed.
