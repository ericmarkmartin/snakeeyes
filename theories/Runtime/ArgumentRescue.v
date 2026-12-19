From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects Collection Tracing LastRoot EdgeTransfer ContextEdge
  ContextActions ContextCases Finalizers DirectFinalization ArgumentSwap ArgsFinalizer
  ArgumentOrder ArgumentDisposal.
Import ListNotations.

(* The callback sets the arguments as before. It also installs itself
   as the exception context. The owner has three edges in order:
   arguments, context, spare. Its argument and spare fields alias. *)
Definition linked_site := Site src (ordinary [payload;spare]) (pool site).
Definition linked := heap linked_site (slot result).
Definition descriptor := ordinary [spare;payload;spare].
Definition resumed order := Boundary linked_site result (ledger order).
Definition answer_out order := Boundary linked_site result (post order).
Definition second twice order := sample order (written twice) (resumed order).
Definition stage twice order := sample order (copy (written twice)) (resumed order).

Lemma owner_shape : object_at linked src descriptor ∧
    detached linked src descriptor [spare] [spare] = final.
Proof. by vm_compute. Qed.

Lemma release_at twice order :
  sample order (stage twice order) (written twice) = awaiting twice order.
Proof. unfold awaiting. rewrite -permute. by destruct order. Qed.

Definition flags (done : bool) : gmap nat bool := {[payload := done]}.
Definition initial_world twice := FinalizerWorld (before twice) rs ∅.
Definition ready_world order := FinalizerWorld active (ledger order) (flags false).
Definition callback_world order :=
  FinalizerWorld linked (ledger order ⊎ {[+ payload +]}) (flags false).
Definition retained := FinalizerWorld linked rs (flags true).

Lemma present_initial twice : live (before twice) payload.
Proof. exists closure. by destruct twice; vm_compute. Qed.

Lemma armed_live h : object_at h payload closure ->
  forall x, flags false !! x = Some false -> live h x.
Proof.
  intros Hd x. rewrite /flags lookup_singleton_Some. intros [<- _]. by exists closure.
Qed.

Lemma begin_ready order : eligible (ready_world order) payload.
Proof. split; [done|apply last_payload]. Qed.

Lemma during order : running (callback_world order) payload.
Proof. split; first done. by rewrite /= gmultiset_elem_of_disj_union gmultiset_elem_of_singleton; right. Qed.

Lemma held_after order :
  last_root linked (ledger order) payload = false ∧
  bit (stamp (callback_world order) payload) payload = true.
Proof. by destruct order; vm_compute. Qed.

Lemma returned_once :
  bit retained payload = true ∧ ¬armed retained payload ∧
  sweep linked rs = linked ∧ reaches linked rs payload.
Proof.
  split; first done. split; first done. split; first by vm_compute.
  eapply ReachEdge with (x := src) (d := descriptor).
  - apply ReachRoot. change (src ∈ rs). by rewrite /rs /roots elem_of_list_to_set_disj; left.
  - exact (proj1 owner_shape).
  - right. right. left. by right; left.
Qed.

Definition outside := [target;spare;singleton].
Definition remaining := ContextCases.roots outside.
Definition abandoned := FinalizerWorld linked remaining (flags true).

Lemma no_new_methods : ready abandoned ∧ ¬armed abandoned payload.
Proof.
  split; last done. intros x.
  rewrite /armed /abandoned /= /flags lookup_singleton_Some. by intros [_ ?].
Qed.

Lemma cyclic_pair :
  size (reclaimed abandoned) = 2 ∧
  reclaimed abandoned !! src = Some descriptor ∧
  reclaimed abandoned !! payload = Some closure ∧
  graph (retire abandoned) = <[src := None]> removed.
Proof. by vm_compute. Qed.
