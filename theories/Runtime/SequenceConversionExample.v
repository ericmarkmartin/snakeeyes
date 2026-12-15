From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictStorage ContainerAllocation ContainerPlan PlannedShapes
  DictFactory ProjectedList DictProjection.
From SnakeEyes.Runtime Require Import SequenceSnapshot.
From SnakeEyes.Runtime Require Import CheckGraph GraphExtension SequenceConversion KeywordExample
  DictFactoryExample DictProjectionExample.

(* Objects 19 and 22 are the copied list and tuple. The shared empty
   tuple has another identity and can be acquired even if 22 is used. *)
Definition at_slot (slot : nat) := Arena (Pool allocator slot 6 17 []) 24.
Definition emit (x : nat) := [x].
Definition methods := list_method space override.
Definition protocol slot := SequenceConversion.model (at_slot slot) methods (finite (at_slot slot) emit).
Definition call slot c := collect_call (protocol slot) (operation c).
Definition listed := install initial (Allocate 19 6 (Elements ListPayload [10;11])).
Definition converted := install listed (Allocate 22 17 (Elements TuplePayload [10;11])).
Definition relisted := install converted (Allocate 23 6 (Elements ListPayload [10;11])).
Definition empty_list := install DictFactoryExample.empty (Allocate 19 6 (Elements ListPayload [])).
Definition canonical := install empty_list (Allocate 24 17 (Elements TuplePayload [])).

(* A subclass can carry a list payload while iteration yields the
   receiver itself instead of those elements. *)
Definition subclass := set_record initial 25 (cls [6]).
Definition special := install subclass (Allocate 19 25 (Elements ListPayload [12;14])).
Definition direct := install special (Allocate 22 17 (Elements TuplePayload [12;14])).
Definition custom := install special (Allocate 22 17 (Elements TuplePayload [19])).
Definition override_list := install special (Allocate 22 6 (Elements ListPayload [19])).

Lemma dictionary_list :
  effect_at (call 19 ToList 14) initial (Returned 19) listed.
Proof.
  exact (allocated_at (at_slot 19) methods (finite (at_slot 19) emit) ToList initial 14
    (Some (blueprint (at_slot 19) ListPayload [10;11])) eq_refl).
Qed.

Lemma list_tuple :
  effect_at (call 22 ToTuple 19) listed (Returned 22) converted.
Proof.
  exact (allocated_at (at_slot 22) methods (finite (at_slot 22) emit) ToTuple listed 19
    (Some (blueprint (at_slot 22) TuplePayload [10;11])) eq_refl).
Qed.

Lemma reference_again :
  effect_at (call 22 ToTuple 22) converted (Returned 22) converted.
Proof. exact (share_at (at_slot 22) methods (finite (at_slot 22) emit) ToTuple converted 22 22 eq_refl). Qed.

Lemma tuple_list :
  effect_at (call 23 ToList 22) converted (Returned 23) relisted.
Proof.
  exact (allocated_at (at_slot 23) methods (finite (at_slot 23) emit) ToList converted 22
    (Some (blueprint (at_slot 23) ListPayload [10;11])) eq_refl).
Qed.

Lemma list_copy :
  effect_at (call 23 ToList 19) converted (Returned 23) relisted.
Proof.
  exact (allocated_at (at_slot 23) methods (finite (at_slot 23) emit) ToList converted 19
    (Some (blueprint (at_slot 23) ListPayload [10;11])) eq_refl).
Qed.

Lemma no_capacity :
  effect_at (call 22 ToList 22) converted (Raised 15) converted.
Proof.
  exact (allocated_at (at_slot 22) methods (finite (at_slot 22) emit) ToList converted 22
    (Some (blueprint (at_slot 22) ListPayload [10;11])) eq_refl).
Qed.

Lemma empty_from_table :
  effect_at (call 19 ToList 18) DictFactoryExample.empty (Returned 19) empty_list.
Proof.
  exact (allocated_at (at_slot 19) methods (finite (at_slot 19) emit) ToList DictFactoryExample.empty 18
    (Some (blueprint (at_slot 19) ListPayload [])) eq_refl).
Qed.

Lemma initialize_empty :
  effect_at (call 22 ListAsTuple 19) empty_list (Returned 24) canonical.
Proof.
  exact (allocated_at (at_slot 22) methods (finite (at_slot 22) emit) ListAsTuple empty_list 19
    (Some (blueprint (at_slot 22) TuplePayload [])) eq_refl).
Qed.

Lemma reuse_empty :
  effect_at (call 22 ToTuple 19) canonical (Returned 24) canonical.
Proof. exact (share_at (at_slot 22) methods (finite (at_slot 22) emit) ToTuple canonical 19 24 eq_refl). Qed.

Lemma direct_payload :
  effect_at (call 22 ListAsTuple 19) special (Returned 22) direct.
Proof.
  exact (allocated_at (at_slot 22) methods (finite (at_slot 22) emit) ListAsTuple special 19
    (Some (blueprint (at_slot 22) TuplePayload [12;14])) eq_refl).
Qed.

Lemma subclass_tuple :
  effect_at (call 22 ToTuple 19) special (Returned 22) custom.
Proof. exact (finite_at (at_slot 22) emit methods ToTuple special 19 TuplePayload eq_refl). Qed.

Lemma subclass_list :
  effect_at (call 22 ToList 19) special (Returned 22) override_list.
Proof. exact (finite_at (at_slot 22) emit methods ToList special 19 ListPayload eq_refl). Qed.

Lemma observed :
  contents_at TuplePayload direct 22 = Some [12;14] /\
  contents_at TuplePayload custom 22 = Some [19] /\
  contents_at ListPayload override_list 22 = Some [19] /\
  contents_at ListPayload relisted 23 = Some [10;11].
Proof. by repeat split. Qed.
