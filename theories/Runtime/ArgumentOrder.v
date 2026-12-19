From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields ArgumentSwap
  CacheProgram LastRoot ContextEdge ContextActions ContextCases ArgsFinalizer.
Import ListNotations.

(* The extra answer root is present during the finalizer only in
   the early case. In the late case the spare is acquired afterward. *)
Definition answer order := sample order target spare.
Definition early order := sample order (Some target) None.
Definition ledger order := register rs (early order).
Definition post order := register rs (Some (answer order)).

Lemma permute order :
  register (register rs (Some old)) (early order) = register (ledger order) (Some old).
Proof. destruct order; rewrite /ledger /early /sample /register; multiset_solver. Qed.

Lemma last_tuple order twice :
  last_root (installed twice) (ledger order) old = true.
Proof. by destruct order,twice; vm_compute. Qed.

Lemma last_payload order :
  last_root active (ledger order) payload = true.
Proof. by destruct order; vm_compute. Qed.

Lemma protected_answer order :
  last_root final rs (answer order) = false.
Proof. by destruct order; vm_compute. Qed.

(* A release can record a regular decrement, or dispatch the callback
   from the installed state when the last old reference disappears. *)
Definition dispose_saved x err w t :=
  t = release x err w ∨ (x = old ∧ err = None ∧ w = published ∧ t = result).

Definition observation order x :=
  swap fields dispose_saved order src target original None x result.

Lemma can_read order :
  readable fields dispose_saved order src src target original None.
Proof. destruct order; intros mid _; [done|intros t _; done]. Qed.

(* For the exact callback history there is one answer in each order.
   Merely applying the public setter gives other possible traces. *)
Theorem observation_exact order x : observation order x ↔ x = answer order.
Proof.
  split.
  - intros (mid & (m & [[_ [_ [_ ->]]] _] & Hset) & Hdrop & ->).
    have Hmid : mid = published.
    { destruct Hdrop as [Heq|(_ & _ & Hmid & _)]; last done.
      destruct Hset as [->|(_ & _ & _ & [] & ->)]; discriminate. }
    subst mid. by destruct order.
  - intros ->. exists published. split; first exact (proj1 (api true)).
    split; [by right|by destruct order].
Qed.

Lemma different x y :
  observation BeforeDrop x -> observation AfterDrop y ->
  x ≠ y ∧ y = args fields result src.
Proof. rewrite !observation_exact. intros -> ->. split; [discriminate|done]. Qed.

(* Each boundary records the live graph, the field history and the
   multiset of ordinary roots. The indicator stays clear throughout. *)
Record boundary := Boundary {
  location : context_site nat;
  status : frame nat;
  handles : gmultiset nat
}.

Definition image b := heap (location b) (slot (status b)).
Definition item b := argument (status b).
Definition copy b :=
  Boundary (location b) (status b) (register (handles b) (Some (item b))).
Definition initial twice := Boundary (live_site twice) original rs.
Definition held twice := copy (initial twice).
Definition written twice := Boundary (live_site twice) published (register rs (Some old)).
Definition awaiting twice order :=
  Boundary (live_site twice) published (register (ledger order) (Some old)).
Definition unwound order := Boundary site result (ledger order).
Definition issued order := Boundary site result (post order).
Definition middle twice order :=
  sample order (copy (written twice)) (unwound order).
Definition reading twice order :=
  sample order (written twice) (middle twice order).

Lemma current_answer twice order : item (reading twice order) = answer order.
Proof. by destruct order. Qed.

Lemma read_exit twice order :
  copy (reading twice order) = sample order (middle twice order) (issued order).
Proof. by destruct order. Qed.

Lemma drop_entry twice order :
  sample order (middle twice order) (written twice) = awaiting twice order.
Proof.
  unfold awaiting. rewrite -permute. by destruct order.
Qed.

Lemma drop_exit twice order :
  sample order (issued order) (middle twice order) = unwound order.
Proof. by destruct order. Qed.
