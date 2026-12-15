From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects TupleView.
Require SnakeEyes.Runtime.GraphTuple.

(* The class identifies the built-in iteration behavior. A tuple
   subclass may have a different iterator even with the same payload. *)
Section Source.
  Context `{Countable Id}.
  Variable cls : Id.
  Implicit Types (h : object_heap Id) (src : option Id) (xs : list Id).

  Definition source_items h src :=
    match src with
    | None => Some []
    | Some x => if GraphTuple.builtin_tuple cls h x then read_tuple h x else None
    end.

  Lemma source_exact h x xs :
    source_items h (Some x) = Some xs <->
    exists d, object_at h x d /\ class_id d = cls /\ kind d = TupleItems xs.
  Proof.
    split.
    - rewrite /source_items. destruct (GraphTuple.builtin_tuple _ _ _) eqn:Hcls; last discriminate.
      intros Hread. apply read_tuple_exact in Hread as (d & Hd & Hkind).
      exists d. rewrite /GraphTuple.builtin_tuple Hd bool_decide_eq_true in Hcls. done.
    - intros (d & Hd & Hcls & Hkind).
      rewrite /source_items /GraphTuple.builtin_tuple Hd (bool_decide_true _ Hcls).
      apply read_tuple_exact. by exists d.
  Qed.

  Lemma source_live h src xs :
    heap_closed h -> source_items h src = Some xs -> Forall (live h) xs.
  Proof.
    intros Hclosed Hread. destruct src as [x|].
    - apply source_exact in Hread as (d & Hd & _ & Hkind).
      apply Forall_forall. intros y Hy. apply (proj1 (Hclosed x d Hd)).
      right; right; right. by rewrite Hkind.
    - injection Hread as <-. constructor.
  Qed.
End Source.
