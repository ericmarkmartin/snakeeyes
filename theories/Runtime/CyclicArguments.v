From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing LastRoot
  TupleRelease QuietPrefix EdgeTransfer Finalizers DirectFinalization Result CacheProgram
  ContextEdge ContextActions ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder
  ArgumentDisposal ArgumentRescue.
Require SnakeEyes.Runtime.GC.
Import ListNotations.

(* The payload has a self-reference in addition to the three fields
   needed by its method. Releasing every tuple element still leaves
   that edge. Neither getter can see a change by this finalizer yet. *)
Definition loop := ordinary [payload;src;target;spare].
Definition cyclic (s : context_site nat) :=
  Site (owner s) (baseline s) (<[payload := Some loop]> (pool s)).
Definition live_site twice := cyclic (ArgsFinalizer.live_site twice).
Definition cyclic_site := cyclic site.
Definition rescued := cyclic linked_site.
Definition before twice := heap (live_site twice) (slot original).
Definition installed twice := heap (live_site twice) (slot published).
Definition pending := heap cyclic_site (slot published).
Definition changed := heap cyclic_site (slot disposed).
Definition linked := heap rescued (slot result).

Definition initial twice := Boundary (live_site twice) original rs.
Definition held twice := copy (initial twice).
Definition written twice := Boundary (live_site twice) published (register rs (Some old)).
Definition awaiting twice order :=
  Boundary (live_site twice) published (register (ledger order) (Some old)).
Definition resumed order := Boundary cyclic_site published (ledger order).
Definition issued := Boundary cyclic_site published (register rs (Some target)).
Definition second twice order := sample order (written twice) (resumed order).
Definition stage twice order := sample order (copy (written twice)) (resumed order).

Lemma release_at twice order :
  sample order (stage twice order) (written twice) = awaiting twice order.
Proof. unfold awaiting. rewrite -permute. by destruct order. Qed.

Lemma closed twice : heap_closed (before twice).
Proof. apply check_closed_exact. by destruct twice; vm_compute. Qed.
Lemma inputs twice : rooted (before twice) rs.
Proof. apply check_inputs. by destruct twice; vm_compute. Qed.
Lemma present_initial twice : live (before twice) payload.
Proof. exists loop. by destruct twice; vm_compute. Qed.
Lemma shape twice : plain (installed twice) old (tuple (items twice)) (items twice).
Proof. by destruct twice; repeat split. Qed.
Lemma last_tuple twice order : last_root (installed twice) (ledger order) old = true.
Proof. by destruct order,twice; vm_compute. Qed.
Lemma empty_slot twice : <[old := None]> (installed twice) = pending.
Proof. by destruct twice; vm_compute. Qed.
Lemma quiet twice order : first pending (ledger order) (rev (items twice)) = None.
Proof. by destruct order,twice; vm_compute. Qed.
Lemma owner_shape : object_at linked src descriptor ∧
    detached linked src descriptor [spare] [spare] = changed.
Proof. by vm_compute. Qed.

Definition path twice order :=
  swap fields (λ _ _ a b,b = a) order src target original None target published ∧
  last_root (installed twice) (ledger order) old = true ∧
  first pending (ledger order) (rev (items twice)) = None.
Lemma checked twice order : path twice order.
Proof.
  split; last by split; [apply last_tuple|apply quiet].
  exists published. split; first exact (proj1 (api true)). by destruct order.
Qed.

Definition waiting := FinalizerWorld pending rs (flags false).
Definition escaped := FinalizerWorld linked rs (flags true).
Definition cleared := FinalizerWorld changed rs (flags true).

Lemma armed_live : forall x, armed waiting x -> live pending x.
Proof.
  intros x. rewrite /armed /waiting /= /flags lookup_singleton_Some.
  intros [<- _]. exists loop. by vm_compute.
Qed.

Lemma selection : armed waiting payload ∧ ¬eligible waiting payload ∧
    reclaimed waiting !! payload = Some loop ∧ bit waiting payload = false ∧
    bit (start waiting payload) payload = true.
Proof.
  split; first done. split; last by vm_compute.
  intros [_ Hwrong]. by vm_compute in Hwrong.
Qed.

Lemma first_sweep : sweep linked rs = linked ∧ size (reclaimed escaped) = 0 ∧
    bit escaped payload = true.
Proof. by vm_compute. Qed.
Lemma second_sweep : last_root changed rs payload = false ∧
    reclaimed cleared !! payload = Some loop ∧ size (reclaimed cleared) = 1 ∧
    graph (retire cleared) = removed.
Proof. by vm_compute. Qed.

Lemma after_entry : finalizers (start waiting payload) = flags true.
Proof. by rewrite /start /= /flags insert_singleton. Qed.
Lemma escaped_stable : retire escaped = escaped.
Proof. by rewrite /retire /escaped /= (proj1 first_sweep). Qed.
Lemma remaining_live h :
  forall x, flags true !! x = Some false -> live h x.
Proof. intros x. rewrite /flags lookup_singleton_Some. by intros [_ ?]. Qed.
Lemma stamped_ready h : ready (FinalizerWorld h rs (flags true)).
Proof. intros x. rewrite /armed /= /flags lookup_singleton_Some. by intros [_ ?]. Qed.

(* The first pass has one successful method call. In this profile the
   method reads the installed tuple, sets the spare, and publishes the
   context edge. The second pass has no call. Counts refer only to the
   modeled records reclaimed after rechecking reachability. *)
Definition returning := FinalizerWorld linked (Finalizers.roots (start waiting payload)) (flags true).
Definition ops : finalizer_ops nat nat :=
  FinalizerOps
    (λ x w out next, x = payload ∧ w = start waiting payload ∧
      bit w x = true ∧ out = Returned tt ∧ next = returning)
    (λ _ _ _ _,False).

Lemma first_pass : pass ops [payload] waiting escaped.
Proof.
  eapply PassStep with (mid := escaped); last constructor.
  split; first exact (proj1 selection). exists returning.
  split.
  - exists (Returned tt),returning. split; last done.
    split; first done. split; first done. split; last done.
    exact (proj2 (proj2 (proj2 (proj2 selection)))).
  - split.
    + split; first done.
      exact (proj2 (start_protected waiting payload)).
    + split.
      * intros x. unfold called. simpl. by rewrite /flags insert_singleton.
      * by vm_compute.
Qed.

Definition cycle w n next :=
  GC.collect (traced_cycle ops) (GC.GCState true false w)
    (Z.of_nat n) (GC.GCState true false next).
Lemma collections :
    cycle waiting 0 (retire escaped) ∧ cycle cleared 1 (retire cleared).
Proof.
  destruct first_sweep as (_ & Hzero & _). destruct second_sweep as (_ & _ & Hone & _).
  split.
  - rewrite -Hzero. exact (pass_collect ops _ _ _ first_pass (stamped_ready _)).
  - rewrite -Hone. exact (pass_collect ops _ _ _ (PassDone _ _) (stamped_ready _)).
Qed.
