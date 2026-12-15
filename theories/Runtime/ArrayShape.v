From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.

Section Shape.
  Context {W O M A E : Type} {maximum : Z}.
  Variable kind : array_kind.
  Variable p : service W O A E.
  Variable next : O -> M -> program W (option O) E.
  Definition model := ArrayProgram.model (worker (maximum:=maximum) kind p next).
  Implicit Types (c d : cursor O) (w mid after : W).

  Lemma empty n w c after :
    seed model n w (Returned c) after -> items c = [] /\ valid c.
  Proof.
    intros H. have Hreserve := pair_of (reserve kind p n) w _ _ H.
    apply reserve_ok in Hreserve as [-> [_ Hvalid]]. done.
  Qed.

  Lemma pushed c x w d after :
    store model c x w (Returned d) after ->
    items d = items c ++ [x] /\ (valid c -> valid d).
  Proof.
    intros H. have Hstore := pair_of (append kind p c x) w _ _ H.
    apply append_ok in Hstore as [Hitems [_ Hvalid]]. done.
  Qed.

  Lemma closed c w v after :
    ArrayDrain.finish model c w (Returned v) after ->
    exists d mid, items d = items c /\ deliver p d mid = (v,after) /\
      (valid c -> valid d /\ (kind = TuplePayload -> capacity d = used d)).
  Proof.
    intros H. have Hfinish := pair_of (ArrayResize.finish kind p c) w _ _ H.
    apply finish_ok in Hfinish as (d & mid & Hitems & Hcap & Hdeliver & Hvalid).
    exists d,mid. split; first done. split; first done. intros Hc. split; first by apply Hvalid.
    intros ->. rewrite /used Hitems Hcap. by apply tuple_trimmed.
  Qed.

  Lemma active_valid it token admitted c w :
    active model it token admitted c w -> valid c.
  Proof.
    intros H. induction H as [n w c mid _ Hseed|c w d mid _ IH Hstep].
    - exact (proj2 (empty _ _ _ _ Hseed)).
    - apply accepted in Hstep as (x & before & _ & Hwrite).
      exact (proj2 (pushed _ _ _ _ _ Hwrite) IH).
  Qed.

  Lemma safe_delivery it token n w v after :
    build model it token n w (Returned v) after ->
    exists d mid, valid d /\ (kind = TuplePayload -> capacity d = used d) /\
      deliver p d mid = (v,after).
  Proof.
    intros Hrun. apply chain_returned in Hrun as (c & start & Hseed & Hloop).
    have Hstart : active model it token (λ _ _ _ _, True) c start.
    { eapply Started; [done|exact Hseed]. }
    destruct (completed _ _ _ _ _ _ _ _ Hloop Hstart)
      as (last & before & ready & Hactive & Hread & Hfinish).
    have Hvalid := active_valid _ _ _ _ _ Hactive.
    apply closed in Hfinish as (d & mid & _ & Hdeliver & Hsafe).
    destruct (Hsafe Hvalid) as [Hd Htrim]. by exists d,mid.
  Qed.
End Shape.

Section Laws.
  Context {W O M E : Type} {maximum : Z}.
  Variable hint : hint_protocol W O E maximum.
  Variable lists : O -> service W O unit E.
  Variable tuples : service W O O E.
  Variable list_next : O -> M -> program W (option O) E.
  Variable tuple_next : O -> unit -> program W (option O) E.
  Variable contains : array_kind -> W -> O -> list O -> Prop.
  Local Notation release := (release_hint hint).
  Local Notation list_build := (λ dst, model (maximum:=maximum) ListPayload (lists dst) list_next).
  Local Notation tuple_build := (model (maximum:=maximum) TuplePayload tuples tuple_next).

  (* Initialization, append order, and preservation across resize are
     proved above. Publishing must expose these contents, and the final
     iterator release must leave them in place. *)
  Lemma contents_laws :
    (forall dst c w done it after,
      deliver (lists dst) c w = (tt,done) -> release it None done after ->
      contains ListPayload after dst (items c)) ->
    (forall c w dst done it after,
      deliver tuples c w = (dst,done) -> release it None done after ->
      contains TuplePayload after dst (items c)) ->
    storage_laws hint list_build tuple_build contains (λ _, items) items.
  Proof.
    intros Hlist Htuple. constructor.
    - intros dst n w c after Hseed. exact (proj1 (empty _ _ _ _ _ _ _ Hseed)).
    - intros n w d after Hseed. exact (proj1 (empty _ _ _ _ _ _ _ Hseed)).
    - intros dst c x w d after Hstore. exact (proj1 (pushed _ _ _ _ _ _ _ _ Hstore)).
    - intros c x w d after Hstore. exact (proj1 (pushed _ _ _ _ _ _ _ _ Hstore)).
    - intros dst c w done it after Hfinish Hdrop.
      apply closed in Hfinish as (d & mid & Hitems & Hdeliver & _).
      rewrite -Hitems. exact (Hlist _ _ _ _ _ _ Hdeliver Hdrop).
    - intros c w dst done it after Hfinish Hdrop.
      apply closed in Hfinish as (d & mid & Hitems & Hdeliver & _).
      rewrite -Hitems. exact (Htuple _ _ _ _ _ _ Hdeliver Hdrop).
  Qed.
End Laws.
