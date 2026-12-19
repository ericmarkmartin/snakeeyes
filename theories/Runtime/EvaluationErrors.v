From Stdlib Require Import ssreflect List.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph EvalScene ExtendedScene.
Import ListNotations.

(* Give each diagnostic in this finite interpreter a distinct class.
   The callback program can keep its existing result identities. *)
Definition memory_class := 24.
Definition arity_class := 25.
Definition body_class := 26.
Definition lookup_class := 27.
Definition build_class := 28.

Definition tagged (item cls : nat) (h : object_heap nat) :=
  <[item := Some (ObjectRecord cls Ordinary ∅ [])]>
  (<[cls := Some (ObjectRecord 0 (ClassBases []) ∅ [])]> h).

Definition diagnostic_pool :=
  tagged memory_error memory_class
    (tagged arity_error arity_class
      (tagged body_error body_class
        (tagged lookup_error lookup_class
          (tagged build_error build_class pool)))).

Lemma closed : heap_closed diagnostic_pool.
Proof. apply check_closed_exact. by vm_compute. Qed.

Lemma stays_live x : live pool x -> live diagnostic_pool x.
Proof.
  have keep (d : object_record nat) (h : object_heap nat) (i : nat) :
      live h x -> live (<[i := Some d]>h) x.
  { intros (old & Hold). destruct (decide (x = i)) as [->|Hne].
    - exists d. by rewrite /object_at /object_heap lookup_insert_eq.
    - exists old. by rewrite /object_at /object_heap lookup_insert_ne. }
  intros Hlive. unfold diagnostic_pool, tagged. by do 10 apply keep.
Qed.

Definition error_types :=
  [(memory_error,memory_class); (arity_error,arity_class); (body_error,body_class);
   (lookup_error,lookup_class); (build_error,build_class)].

Lemma class_of_error e c : (e,c) ∈ error_types ->
  object_at diagnostic_pool e (ObjectRecord c Ordinary ∅ []) ∧ is_class diagnostic_pool c.
Proof.
  intros Hin. rewrite /error_types !elem_of_cons elem_of_nil in Hin.
  repeat destruct Hin as [He|Hin]; last done.
  all: injection He as -> ->; split; [by vm_compute|apply check_class_exact; by vm_compute].
Qed.
