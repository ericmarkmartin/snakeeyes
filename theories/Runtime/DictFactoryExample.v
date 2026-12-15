From Stdlib Require Import ssreflect Lia.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Collection Tracing CheckGraph
  SequenceStorage DictWalk DictStorage KeywordExample ContainerAllocation DictFactory.

Definition allocator := Config 18 3 15.
Definition pins := [15;14].
Definition initial_roots : gmultiset nat := list_to_set_disj pins.
Definition allocated_roots := initial_roots ⊎ {[+ 18 +]}.
Definition actual_roots := allocated_roots ∖ {[+ 14 +]}.
Definition empty := install_rows allocator initial [].
Definition copied := install_rows allocator initial (compact cells).
Definition remaining := remove_cell Nat.eqb 11 cells.
Definition edited := put_dictionary copied 14 KeywordExample.header remaining.

Lemma initial_ready : items_live (sequence_part initial) pins.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. vm_compute. reflexivity. Qed.

Lemma class_ready : is_class (sequence_heap (sequence_part initial)) 3.
Proof. apply check_class_exact. vm_compute. reflexivity. Qed.

Lemma creation :
  reserve allocator initial None = Returned 18 /\ finish allocator initial None = empty /\
  stored_entries empty 18 = Some [] /\
  reserve allocator initial (Some 14) = Returned 18 /\
  finish allocator initial (Some 14) = copied /\
  reserve allocator edited None = Raised 15 /\ finish allocator edited None = edited.
Proof. vm_compute. by repeat split. Qed.

Lemma shallow :
  stored_cells copied 14 = Some cells /\
  stored_cells copied 18 = Some [Some (10,12); Some (11,14)] /\
  stored_entries edited 14 = Some [(10,12)] /\
  stored_entries edited 18 = Some [(10,12);(11,14)].
Proof. vm_compute. by repeat split. Qed.

Lemma no_source_root : 14 ∉ actual_roots.
Proof. rewrite elem_of_multiplicity. vm_compute. lia. Qed.

Lemma copy_keeps_source :
  14 ∈ mark (sequence_heap (sequence_part edited)) actual_roots.
Proof. vm_compute. reflexivity. Qed.
