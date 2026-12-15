From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From Stdlib Require Import ZArith List.
Import ListNotations.
From SnakeEyes.Runtime Require Import Length LengthHint Indexed Collections WithIterator OnError.
From SnakeEyes.Runtime Require Import SequenceIterator EffectLoop ArrayDrain ArrayTrace.

(* A list worker gets an already allocated list. A tuple worker owns
   whatever storage it creates, and may change its identity on resize.
   Their cursors and the representations of partial storage can differ. *)
Section Model.
  Context {W O M C D E : Type} {maximum : Z}.
  Local Notation len := (length_value maximum).
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : hint_protocol W O E maximum.
  Variable defaults : array_kind -> len.
  Variable allocate : effect W O E.
  Variable lists : O -> array_worker W O M len C unit E.
  Variable tuples : array_worker W O unit len D O E.

  Definition protocol : sequence_iterator W O M E maximum :=
    SequenceIterator get capture hint defaults allocate
      (λ dst, build (lists dst)) (λ it, build tuples it tt).

  Definition list_input dst := may_extend protocol dst.
  Definition tuple_input := may_build protocol.

  Lemma converted_list src dst mid it seen n before out done closed :
    effect_at (get src) mid (Returned it) seen ->
    effect_at (estimate hint (defaults ListPayload) src) seen (Returned n) before ->
    effect_at (build (lists dst) it (capture seen it) n) before out done ->
    (forall after, release_hint hint it (pending out) done after <-> after = closed) ->
    effect_at (fill protocol dst src) mid out closed.
  Proof.
    intros Hopen Hhint Hwork Hdrop.
    exact (served_at get capture (estimate hint (defaults ListPayload))
      (build (lists dst)) (release_hint hint) src mid it seen n before out done closed
      Hopen Hhint Hwork Hdrop).
  Qed.

  Lemma converted_tuple src w it seen n before out done closed :
    effect_at (get src) w (Returned it) seen ->
    effect_at (estimate hint (defaults TuplePayload) src) seen (Returned n) before ->
    effect_at (build tuples it tt n) before out done ->
    (forall after, release_hint hint it (pending out) done after <-> after = closed) ->
    effect_at (as_tuple protocol src) w out closed.
  Proof.
    intros Hopen Hhint Hwork Hdrop.
    exact (served_at get dynamic (estimate hint (defaults TuplePayload))
      (tuple_worker protocol) (release_hint hint) src w it seen n before out done closed
      Hopen Hhint Hwork Hdrop).
  Qed.

  Definition tuple_yielded src w y after xs :=
    exists it opened n measured d start last seen ready final,
      get src w (Returned it) opened /\
      estimate hint (defaults TuplePayload) src opened (Returned n) measured /\
      seed tuples n measured (Returned d) start /\
      path tuples it tt d start xs last seen /\
      read tuples it tt seen (Returned None) ready /\
      finish tuples last ready (Returned y) final /\
      release_hint hint it None final after.

  Lemma tuple_success src w y after :
    as_tuple protocol src w (Returned y) after ->
    exists xs, tuple_yielded src w y after xs.
  Proof.
    intros Hstep. apply chain_returned in Hstep as (it & opened & Hget & final & Hrun & Hdrop).
    apply chain_returned in Hrun as (n & measured & Hhint & Hbuild).
    apply chain_returned in Hbuild as (d & start & Hseed & Hloop).
    apply success in Hloop as (xs & last & seen & ready & Hpath & Hread & Hfinish).
    exists xs. by exists it,opened,n,measured,d,start,last,seen,ready,final.
  Qed.

  Definition list_yielded src w dst after xs :=
    exists mid it opened n measured c start last seen ready final,
      allocate w (Returned dst) mid /\ get src mid (Returned it) opened /\
      estimate hint (defaults ListPayload) src opened (Returned n) measured /\
      seed (lists dst) n measured (Returned c) start /\
      path (lists dst) it (capture opened it) c start xs last seen /\
      read (lists dst) it (capture opened it) seen (Returned None) ready /\
      finish (lists dst) last ready (Returned tt) final /\
      release_hint hint it None final after.

  Lemma list_success src w dst after :
    as_list protocol src w (Returned dst) after ->
    exists xs, list_yielded src w dst after xs.
  Proof.
    intros Hrun. apply chain_returned in Hrun as (x & mid & Hnew & Hfill).
    apply chain_returned in Hfill as ([] & closed & Hstep & [= ->] & ->).
    apply chain_returned in Hstep as (it & opened & Hget & final & Hrun & Hdrop).
    apply chain_returned in Hrun as (n & measured & Hhint & Hbuild).
    apply chain_returned in Hbuild as (c & start & Hseed & Hloop).
    apply success in Hloop as (xs & last & seen & ready & Hpath & Hread & Hfinish).
    exists xs. by exists mid,it,opened,n,measured,c,start,last,seen,ready,final.
  Qed.

  Definition yielded kind :=
    match kind with ListPayload => list_yielded | TuplePayload => tuple_yielded end.
End Model.

(* The worker controls the initialized prefix. A separate preservation
   condition covers the final release of the iterator, which can reenter. *)
Section Contents.
  Context {W O M C D E : Type} {maximum : Z}.
  Local Notation len := (length_value maximum).
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : hint_protocol W O E maximum.
  Variable defaults : array_kind -> len.
  Variable allocate : effect W O E.
  Variable lists : O -> array_worker W O M len C unit E.
  Variable tuples : array_worker W O unit len D O E.
  Local Notation m := (protocol get capture hint defaults allocate lists tuples).
  Variable contains : array_kind -> W -> O -> list O -> Prop.
  Variable list_items : O -> C -> list O.
  Variable tuple_items : D -> list O.
  Local Notation release := (release_hint hint).

  Record storage_laws : Prop := StorageLaws {
    list_empty : forall dst n w c after,
      seed (lists dst) n w (Returned c) after -> list_items dst c = [];
    tuple_empty : forall n w d after,
      seed tuples n w (Returned d) after -> tuple_items d = [];
    list_push : forall dst c x w d after, store (lists dst) c x w (Returned d) after ->
      list_items dst d = list_items dst c ++ [x];
    tuple_push : forall c x w d after, store tuples c x w (Returned d) after ->
      tuple_items d = tuple_items c ++ [x];
    list_closed : forall dst c w done it after,
      finish (lists dst) c w (Returned tt) done -> release it None done after ->
      contains ListPayload after dst (list_items dst c);
    tuple_closed : forall d w dst done it after,
      finish tuples d w (Returned dst) done -> release it None done after ->
      contains TuplePayload after dst (tuple_items d)
  }.

  Lemma contents_of kind src w dst after :
    storage_laws ->
    collect_iterator m kind src w (Returned dst) after ->
    exists xs, yielded get capture hint defaults allocate lists tuples kind src w dst after xs /\ contains kind after dst xs.
  Proof.
    intros [Hlempty Htempty Hlpush Htpush Hlclose Htclose] Hrun.
    destruct kind.
    - destruct (list_success get capture hint defaults allocate lists tuples _ _ _ _ Hrun)
        as (xs & Hpath0).
      exists xs. split; first exact Hpath0. destruct Hpath0
        as (mid & it & opened & n & measured & c & start & last & seen & ready & done &
            _ & _ & _ & Hseed & Hpath & _ & Hfinish & Hdrop).
      have Hshape := Hlclose _ _ _ _ _ _ Hfinish Hdrop.
      by rewrite (prefix_contents _ _ _ (list_items dst) (Hlpush dst) _ _ _ _ _ Hpath)
        (Hlempty _ _ _ _ _ Hseed) in Hshape.
    - destruct (tuple_success get capture hint defaults allocate lists tuples _ _ _ _ Hrun)
        as (xs & Hpath0).
      exists xs. split; first exact Hpath0. destruct Hpath0
        as (it & opened & n & measured & d & start & last & seen & ready & done &
            _ & _ & Hseed & Hpath & _ & Hfinish & Hdrop).
      have Hshape := Htclose _ _ _ _ _ _ Hfinish Hdrop.
      by rewrite (prefix_contents _ _ _ tuple_items Htpush _ _ _ _ _ Hpath)
        (Htempty _ _ _ _ Hseed) in Hshape.
  Qed.
End Contents.
