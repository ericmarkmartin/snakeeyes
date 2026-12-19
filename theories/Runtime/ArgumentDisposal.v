From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects LastRoot ContextEdge ContextActions
  ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder.

(* The dying payload does not escape through this callback. Recheck
   that fact in the new graph before erasing its record. *)
Definition cleared := Site src (baseline site) (<[payload := None]> (pool site)).
Definition removed := heap cleared (slot result).
Definition complete order := Boundary cleared result (ledger order).
Definition issued_live order := Boundary cleared result (post order).
Definition second twice order := sample order (written twice) (complete order).
Definition stage twice order := sample order (copy (written twice)) (complete order).

Lemma exact_heap : <[payload := None]> final = removed.
Proof. by vm_compute. Qed.

Lemma dying : object_at final payload closure.
Proof. by vm_compute. Qed.

Lemma no_escape order : last_root final (ledger order) payload = true.
Proof. by destruct order; vm_compute. Qed.

Lemma still_held order : last_root removed rs (answer order) = false.
Proof. by destruct order; vm_compute. Qed.

Lemma next_value twice order : item (second twice order) = answer order.
Proof. by destruct order. Qed.

Lemma release_at twice order :
  sample order (stage twice order) (written twice) = awaiting twice order.
Proof. unfold awaiting. rewrite -permute. by destruct order. Qed.
