From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IteratorAcquisition
  LengthHint SequenceIterator.

(* PySequence_Fast borrows its input. The mapping helpers instead own
   the method result and release it immediately after PyObject_GetIter.
   The iterator returned by that first acquisition always remains owned
   until after PySequence_List, including when the two objects alias. *)
Inductive input_mode := BorrowInput | ConsumeInput.

Record list_conversion (W O E : Type) := ListConversion {
  first_iter : O -> effect W O E;
  is_type_error : E -> bool;
  list_from : O -> effect W O E;
  drop_ref : O -> option E -> W -> W -> Prop
}.
Arguments ListConversion {W O E} _ _ _ _.
Arguments first_iter {W O E} _.
Arguments is_type_error {W O E} _.
Arguments list_from {W O E} _.
Arguments drop_ref {W O E} _.

(* The standard iterable path acquires a second iterator. Its input is
   the first iterator, so the length hint is also taken from that object. *)
Definition nested_list {W O M E maximum} (m : sequence_iterator W O M E maximum)
    (matches : E -> bool) :=
  ListConversion (get_stream m) matches (as_list m) (release_hint (hints m)).

Section Convert.
  Context {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable explain : O -> E -> W -> E -> W -> Prop.
  Local Notation get := (checked_get (first_iter p) (is_type_error p) explain).
  Local Notation release := (drop_ref p).

  Definition handoff mode x :=
    match mode with
    | BorrowInput => get x
    | ConsumeInput => cleanup release x (get x)
    end.
  Definition build it := cleanup release it (list_from p it).
  Definition convert mode x := chain (handoff mode x) build.

  Lemma handoff_success mode x w it after :
    handoff mode x w (Returned it) after <->
    match mode with
    | BorrowInput => first_iter p x w (Returned it) after
    | ConsumeInput => exists mid, first_iter p x w (Returned it) mid /\ release x None mid after
    end.
  Proof.
    destruct mode; first apply checked_returned.
    split; intros (mid & Hit & Hd); exists mid; split.
    - by apply checked_returned in Hit.
    - done.
    - by apply checked_returned.
    - done.
  Qed.

  Lemma successful mode x w y after :
    convert mode x w (Returned y) after <->
    exists it mid last, handoff mode x w (Returned it) mid /\
      list_from p it mid (Returned y) last /\ release it None last after.
  Proof.
    rewrite /convert chain_returned. split.
    - intros (it & mid & H & last & Hlist & Hd). by exists it,mid,last.
    - intros (it & mid & last & H & Hlist & Hd). exists it,mid. split; first done. by exists last.
  Qed.

  Lemma failure mode x w e after :
    convert mode x w (Raised e) after <->
    handoff mode x w (Raised e) after \/
    exists it mid last, handoff mode x w (Returned it) mid /\
      list_from p it mid (Raised e) last /\ release it (Some e) last after.
  Proof.
    rewrite /convert chain_raised. split.
    - intros [H|(it & mid & H & last & Hlist & Hd)]; first by left.
      right. by exists it,mid,last.
    - intros [H|(it & mid & last & H & Hlist & Hd)]; first by left.
      right. exists it,mid. split; first done. by exists last.
  Qed.

  Lemma handoff_at mode x w r mid next :
    effect_at (get x) w r mid ->
    (match mode with
     | BorrowInput => next = mid
     | ConsumeInput => forall after, release x (pending r) mid after <-> after = next
     end) ->
    effect_at (handoff mode x) w r next.
  Proof.
    intros Hget. destruct mode; first by intros ->.
    intros Hd. exact (cleanup_at _ _ _ _ _ _ _ Hget Hd).
  Qed.

  Lemma convert_at mode x w it mid out last next :
    effect_at (handoff mode x) w (Returned it) mid ->
    effect_at (list_from p it) mid out last ->
    (forall after, release it (pending out) last after <-> after = next) ->
    effect_at (convert mode x) w out next.
  Proof.
    intros Hget Hlist Hd. apply (chain_success_at _ _ it w mid); first done.
    exact (cleanup_at _ _ _ _ _ _ _ Hlist Hd).
  Qed.

  Lemma acquisition_error_at mode x w e next :
    effect_at (handoff mode x) w (Raised e) next ->
    effect_at (convert mode x) w (Raised e) next.
  Proof. apply chain_error_at. Qed.
End Convert.
