From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result LastRoot Weakrefs WeakStorage WeakHandoff
  CacheProgram CacheScene CacheSchedule ImportSurface ImportRunner ImportScene
  ByteImportRunner ByteImportScene ByteImportSchedule.

(* The loader returns a fresh ordinary result without installing it.
   The observer and its listener are distinct from the result and the
   decoded name. The wait token is unused on this path. *)
Definition observer := 18.
Definition listener := wait_token.
Definition watch : weak_hooks nat nat :=
  {| weak_class := λ _,0; none_id := none_value;
     supports_weak := λ _ x,x = transient; is_callable := λ _ x,x = listener;
     on_create_error := λ _ _ _ _ _ _,False; on_invalid_weak := λ _ _ _ _ _,False |}.
Definition pointed cb :=
  register_weak (WeakWorld pool ∅) observer 0 WeakRef transient (Some cb).
Definition watched := pointed listener.
Definition cleared := remove_listener (expire watched transient) observer 0.
Definition alone : gmultiset nat := ∅ ⊎ {[+ observer +]}.
Definition loaded := from_empty Missing CacheSchedule.read hooks.
Definition first_drop := retire_last name None loaded.
Definition second_drop := retire_last transient None first_drop.

Lemma decoded :
  decode_name (fixture LastOwner) encoded (initial LastOwner) =
  (Returned name,initial LastOwner).
Proof. by vm_compute. Qed.
Lemma obtained :
  run_obtain (callbacks (fixture LastOwner)) name (initial LastOwner) =
  (Returned transient,loaded).
Proof. by vm_compute. Qed.

Lemma order :
  slot loaded = Missing /\ slot first_drop = Missing /\ slot second_drop = Missing /\
  retire_last name None second_drop = delivered LastOwner /\
  slot (delivered LastOwner) = Missing /\
  retire_last transient None (delivered LastOwner) = closed LastOwner /\
  slot (closed LastOwner) = New.
Proof. vm_compute. repeat split. Qed.

Lemma observer_fresh : pool !! observer = None.
Proof. by vm_compute. Qed.
Lemma observer_class : is_class pool (weak_class watch WeakRef).
Proof. apply check_class_exact. by vm_compute. Qed.
Lemma listener_live : live pool listener.
Proof. apply check_live_exact. by vm_compute. Qed.
Lemma none_live : live (weak_heap cleared) (none_id watch).
Proof. apply check_live_exact. by vm_compute. Qed.
Lemma last_observer : last_root (weak_heap cleared) ∅ observer = true.
Proof. by vm_compute. Qed.
Lemma last_result : last_root (weak_heap watched) alone transient = true.
Proof. by vm_compute. Qed.
Lemma held_result : last_root (weak_heap watched) (alone ⊎ {[+ transient +]}) transient = false.
Proof. apply extra_root. Qed.

(* A listener which is itself the target would be a strong edge.
   A lone observer root would then suffice to prevent retirement. *)
Lemma self_listener : last_root (weak_heap (pointed transient)) alone transient = false.
Proof.
  apply (edge_keeps_live _ _ _ observer (weak_record 0 (Some transient))).
  - by vm_compute.
  - apply weak_edges. by right.
Qed.
