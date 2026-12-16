From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects Objects CheckGraph Tracing
  ParseArgs GraphArguments ArgumentChoice.

(* An initialized tuple subclass with an inherited class, a separate
   value and two reserved exceptions. Only the receiver and the two
   exceptions are rooted at entry. *)
Inductive sample := Empty | Single | Repeated | Other.
Definition system := 1%nat.
Definition typ := 2%nat.
Definition target := 3%nat.
Definition value := 4%nat.
Definition record c k : object_record nat := ObjectRecord c k ∅ [].
Definition receiver k :=
  record (match k with Other => 0 | _ => 5 end) (match k with Empty => TupleItems [] | Single => TupleItems [value]
            | Repeated => TupleItems [value;value] | Other => Ordinary end).
Definition snapshot k : object_heap nat :=
  <[target := Some (receiver k)]>
  (<[value := Some (record 0 Ordinary)]>
  (<[system := Some (record 0 Ordinary)]>
  (<[typ := Some (record 0 Ordinary)]>
  (<[5 := Some (record 0 (ClassBases [6]))]>
  (<[6 := Some (record 0 (ClassBases []))]>
  (<[0 := Some (record 0 (ClassBases []))]> ∅)))))).
Definition reserved : gmultiset nat := {[+ system +]} ⊎ {[+ typ +]}.
Definition initial_roots := reserved ⊎ {[+ target +]}.
Definition outcome k (allow : bool) :=
  match k with
  | Empty => if allow then Returned target else Raised typ
  | Single => Returned value
  | Repeated => Raised typ
  | Other => Raised system
  end.
Definition result_id {A : Type} (out : api_result A A) :=
  match out with Returned x | Raised x => x end.
Definition final_roots k allow := reserved ⊎ {[+ result_id (outcome k allow) +]}.
Definition after k allow := sweep (snapshot k) (final_roots k allow).
Definition unused k allow := candidates (snapshot k) (final_roots k allow).

Lemma closed k : heap_closed (snapshot k).
Proof. apply check_closed_exact. by destruct k; vm_compute. Qed.
Lemma ready k : rooted (snapshot k) initial_roots.
Proof.
  intros x. rewrite /initial_roots /reserved !gmultiset_elem_of_disj_union
    !gmultiset_elem_of_singleton.
  intros [[-> | ->] | ->]; apply check_live_exact; by destruct k; vm_compute.
Qed.
Lemma returned k allow :
  answer system typ allow target (snapshot k) = outcome k allow.
Proof. by destruct k,allow; vm_compute. Qed.

Lemma kept k allow : live (after k allow) (result_id (outcome k allow)).
Proof. apply check_live_exact. by destruct k,allow; vm_compute. Qed.

Lemma owner_retired k allow : outcome k allow <> Returned target ->
  unused k allow !! target = Some (receiver k).
Proof. by destruct k,allow; intros H; try done; vm_compute. Qed.

Lemma value_retired k allow : outcome k allow <> Returned value ->
  unused k allow !! value = Some (record 0 Ordinary).
Proof. by destruct k,allow; intros H; try done; vm_compute. Qed.
