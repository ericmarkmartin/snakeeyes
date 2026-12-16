From Stdlib Require Import ssreflect.
From stdpp Require Import list gmultiset.
From SnakeEyes.Runtime Require Import Objects Result LastRoot Weakrefs WeakStorage
  CacheScene ImportScene ByteLifetime ImportRescue RescueGraph.

(* This external action closes the second client result first, then
   removes the table entry. It releases key and value only after the
   mapping has stopped advertising the hit. *)
Definition relinquished := rescue transient None repeated.
Definition removed := State (plan relinquished) (install (cache relinquished) Missing)
  (imports relinquished).
Definition key_released := rescue name None removed.
Definition value_released := rescue transient None key_released.

Lemma no_refinalization :
  relinquished = retire transient None repeated ∧
  key_released = retire name None removed ∧
  value_released = retire transient None key_released.
Proof. repeat apply conj; apply no_repeat; vm_compute; repeat constructor. Qed.

Lemma absent :
  slot relinquished = Brief ∧ slot removed = Missing ∧ slot key_released = Missing ∧
  slot value_released = Missing ∧ releases (history (cache value_released)) = 6.
Proof. by vm_compute. Qed.

Lemma last_reference : last_root (weak_heap cleared) table observer = true.
Proof. by vm_compute. Qed.
