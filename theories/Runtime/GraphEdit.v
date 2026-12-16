From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset.
From SnakeEyes.Runtime Require Import Objects Tracing.

(* Edits that can run with any number of outstanding roots, including
   aliases in suspended callers. Retirement needs separate evidence. *)
Section Edits.
  Context `{Countable Id}.
  Implicit Types h k : object_heap Id.

  Inductive graph_edit : object_heap Id -> object_heap Id -> Prop :=
  | SameGraph h : graph_edit h h
  | PutField h obj d name value :
      object_at h obj d -> live h value ->
      graph_edit h (<[obj := Some (put_attribute d name value)]> h)
  | AddRecord h obj d :
      h !! obj = None -> record_valid (<[obj := Some d]> h) d ->
      graph_edit h (<[obj := Some d]> h)
  | ComposeEdits h mid k : graph_edit h mid -> graph_edit mid k -> graph_edit h k.

  Lemma edit_live h k :
    graph_edit h k -> forall x, live h x -> live k x.
  Proof.
    induction 1; intros x Hx; try done; [by apply live_insert|by apply live_insert|eauto].
  Qed.

  Lemma edit_roots h k (rs : gmultiset Id) :
    graph_edit h k -> rooted h rs -> rooted k rs.
  Proof. intros He Hr x Hx. apply (edit_live _ _ He), Hr, Hx. Qed.

  Lemma edit_closed h k :
    graph_edit h k -> heap_closed h -> heap_closed k.
  Proof.
    induction 1; intros Hclosed; first done.
    - eapply heap_put_attribute; eassumption.
    - eapply heap_allocate; eassumption.
    - by auto.
  Qed.
End Edits.
