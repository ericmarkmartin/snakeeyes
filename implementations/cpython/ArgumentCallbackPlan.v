From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram ContextCases ArgsFinalizer
  ArgumentSwap ArgumentOrder.
From SnakeEyes.CPython Require Import ExactCountUpdate ArgumentDropPlan.

(* Temporary protection is present throughout the finalizer. The
   original client's answer is already a root in the early case. *)
Definition callback_base order := register (ledger order) (Some payload).
Definition callback_held order := register (callback_base order) (Some target).
Definition callback_copy order := register (callback_held order) (Some spare).

Local Notation room := (retainable argument_outside argument_fixed).
Local Notation shared := (shared_after argument_outside argument_fixed).

Lemma target_present : live active target.
Proof. by exists (tuple [7%nat]). Qed.

Lemma spare_present : live active spare.
Proof. by exists (tuple [8%nat]). Qed.

Lemma callback_get order : room active (callback_base order) target.
Proof. right. by destruct order; vm_compute. Qed.

Lemma callback_retain order : room active (callback_held order) spare.
Proof. right. by destruct order; vm_compute. Qed.

Lemma callback_set order : room active (callback_copy order) spare.
Proof. right. by destruct order; vm_compute. Qed.

Lemma callback_displaced order : shared final (callback_copy order) target.
Proof. right. by destruct order; vm_compute. Qed.

Lemma callback_return order : shared final (callback_held order) spare.
Proof. right. by destruct order; vm_compute. Qed.

Lemma callback_dispose order : shared final (callback_base order) target.
Proof. right. by destruct order; vm_compute. Qed.
