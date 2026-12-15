From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Indexed
  Collections SequenceIterator SequenceStorage ArrayResize HintExample ArrayDrainExample
  ArraySchedule GraphCollection GraphCollectionAPI Remainder.

(* Four is the source, five a repeatable value, and six and seven
   the two exception reserves. Eight and nine are fresh candidates. *)
Definition cls := Some (ObjectRecord 0 (ClassBases []) ∅ []).
Definition node c := Some (ObjectRecord (c : nat) Objects.Ordinary ∅ []).
Definition initial : object_heap nat := list_to_map [
  (0,cls); (1,cls); (2,cls); (3,cls); (4,node 3); (5,node 3);
  (6,node 10); (7,node 10); (10,cls)
].
Definition ops : sequence_effects nat nat :=
  {| family_class k := match k with ListPayload => 1 | TuplePayload => 2 end;
     on_index_error _ w e after := e = 6 /\ after = w;
     on_build_error _ w e after := e = 7 /\ after = w;
     on_item_release _ w after := after = w;
     tuple_is_shared _ _ := False |}.
Definition cfg := CollectionConfig ops 4 7 (λ _, 6).
Definition start xs addresses := QueueState (SequenceWorld initial ∅) xs [] addresses.
Definition sample := [5;5;4].
Definition incoming := start sample [8;9].
Definition small := start sample [8].
Definition mid := committed cfg incoming TuplePayload 8 [9].
Definition last := committed cfg mid ListPayload 9 [].
Definition alone := committed cfg small TuplePayload 8 [].

Definition repeated := [5;5;5;4;6].
Definition interrupted := start repeated [8;9].
Definition remaining := cancelled interrupted (Retire Grow) one ListPayload.
Definition recovered := committed cfg remaining TuplePayload 8 [9].

Lemma closed : heap_closed initial.
Proof. apply check_closed_exact. vm_compute. reflexivity. Qed.

Lemma valid xs addresses :
  NoDup addresses -> (forall y, y ∈ addresses -> y = 8 \/ y = 9) ->
  safe cfg (start xs addresses).
Proof.
  intros Hnd Hslots. constructor.
  - apply check_live_exact. reflexivity.
  - reflexivity.
  - intros []. all: apply check_class_exact; reflexivity.
  - apply check_live_exact. reflexivity.
  - intros e. apply check_live_exact. reflexivity.
  - exact Hnd.
  - intros y Hy. destruct (Hslots y Hy) as [-> | ->]; reflexivity.
Qed.

Lemma pair_ready xs : safe cfg (start xs [8;9]).
Proof. apply valid; [repeat constructor; set_solver|set_solver]. Qed.

Lemma small_ready : safe cfg small.
Proof. apply valid; [repeat constructor; set_solver|set_solver]. Qed.

Lemma live_sample : items_live (graph incoming) sample.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. reflexivity. Qed.

Lemma live_repeated : items_live (graph interrupted) repeated.
Proof. rewrite /items_live -Forall_forall -check_roots_exact. reflexivity. Qed.

Example simultaneous :
  once cfg Available one incoming = (Returned 9,last) /\
  contents (storage cfg) TuplePayload last 8 = Some sample /\
  contents (storage cfg) ListPayload last 9 = Some [].
Proof. vm_compute. repeat split; reflexivity. Qed.

Example second_failed :
  once cfg Available one small = (Raised 7,alone) /\
  contents (storage cfg) TuplePayload alone 8 = Some sample /\
  once cfg (Retire Trim) three incoming = (Raised 6,mid).
Proof. vm_compute. repeat split; reflexivity. Qed.

(* Stop after the third occurrence of five, then retry the remaining
   queue. The error object six is also the last yielded item. *)
Example retry :
  convert cfg (Retire Grow) one ListPayload interrupted = (Raised 6,remaining) /\
  waiting remaining = [4;6] /\ retained remaining = [5;5] /\
  convert cfg Available one TuplePayload remaining = (Returned 8,recovered) /\
  contents (storage cfg) TuplePayload recovered 8 = Some [4;6] /\
  retained recovered = [5;5].
Proof. vm_compute. repeat split; reflexivity. Qed.
