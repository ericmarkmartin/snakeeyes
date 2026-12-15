From Stdlib Require Import ssreflect Lia.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Objects Collection Tracing CheckGraph Indexed
  SequenceStorage DictWalk DictStorage Collections ContainerAllocation ContainerPlan DictFactory
  KeywordExample DictFactoryExample ProjectedList DictProjection.

Definition space := Pool allocator 19 6 17 [20;21].
Definition duplicate := Pool allocator 19 6 17 [20;20].
Definition short := Pool allocator 19 6 17 [20].
Definition occupied := Pool allocator 14 6 17 [20;21].
Definition override (_ : projection) (x : nat) := [x].
Definition routes := model space (list_method space override).
Definition key_list := final space Keys initial 14.
Definition value_list := final space Values initial 14.
Definition item_list := final space Items initial 14.
Definition tuples := [row space 20 (10,12);row space 21 (11,14)].
Definition all_roots := initial_roots ⊎ {[+ 19 +]}.
Definition saved := all_roots ∖ {[+ 14 +]}.
Definition reduced := put_dictionary item_list 14 KeywordExample.header remaining.
Definition holes := remove_cell Nat.eqb 10 remaining.
Definition detached := put_dictionary reduced 14 KeywordExample.header holes.
Definition invoked := install initial (Allocate 19 6 (Elements ListPayload [16])).

Lemma ready_items :
  project space Items (live_entries cells) = Some (vector space tuples [20;21]) /\
  prepare initial (jobs (vector space tuples [20;21])) = Some item_list.
Proof. split; reflexivity. Qed.

Lemma snapshots :
  outcome space Keys initial 14 = Returned 19 /\
  outcome space Values initial 14 = Returned 19 /\
  outcome space Items initial 14 = Returned 19 /\
  storage_contents ListPayload (sequence_part key_list) 19 = Some [10;11] /\
  storage_contents ListPayload (sequence_part value_list) 19 = Some [12;14] /\
  storage_contents ListPayload (sequence_part item_list) 19 = Some [20;21].
Proof. vm_compute. by repeat split. Qed.

Lemma intact :
  stored_entries detached 14 = Some [] /\
  storage_contents ListPayload (sequence_part detached) 19 = Some [20;21] /\
  storage_contents TuplePayload (sequence_part detached) 20 = Some [10;12] /\
  storage_contents TuplePayload (sequence_part detached) 21 = Some [11;14].
Proof. vm_compute. by repeat split. Qed.

Lemma retained :
  ∀ x, x ∈ [10;11;12;14;20;21] ->
    x ∉ saved /\ x ∈ mark (sequence_heap (sequence_part detached)) saved.
Proof.
  intros x. rewrite !elem_of_cons elem_of_nil elem_of_multiplicity.
  intros [->|[->|[->|[->|[->|[->|[]]]]]]]; split; vm_compute; try reflexivity; lia.
Qed.

(* Running out of tuple identities, reusing one twice, and detecting an
   occupied result slot after tuple preflight all preserve the original heap. *)
Lemma atomic_failure :
  choose (request duplicate Items) initial 14 = None /\
  choose (request short Items) initial 14 = None /\
  choose (request occupied Items) initial 14 = None /\
  final occupied Items initial 14 = initial /\
  outcome occupied Items initial 14 = Raised 15.
Proof. vm_compute. by repeat split. Qed.

Lemma exact_bypass :
  collect_call routes (Project Mapping Items) 14 initial (Returned 19) item_list.
Proof. apply mapping_at; done. Qed.

Lemma arbitrary_items :
  collect_call routes (Project Mapping Items) 16 initial (Returned 19) invoked /\
  storage_contents ListPayload (sequence_part invoked) 19 = Some [16] /\
  storage_contents TuplePayload (sequence_part invoked) 16 = None.
Proof.
  split; last by split. apply method_call; first done. apply list_shape. done.
Qed.
