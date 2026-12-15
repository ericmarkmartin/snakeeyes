From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictWalk DictStorage GraphCursor ContainerAllocation ContainerPlan PlannedShapes
  DictFactory.
From SnakeEyes.Runtime Require Import ProjectedList.

(* Resolve the storage route only. A non-exact mapping uses the supplied
   callback effect, which can mutate the world before raising or returning
   an arbitrary exact list. *)
Definition method (Id : Type) `{Countable Id} :=
  projection -> Id -> effect (dictionary_world Id) Id Id.

Section Dispatch.
  Context `{Countable Id}.
  Variable p : pool Id.
  Variable invoke : method Id.
  Local Notation state := (dictionary_world Id).
  Local Notation base := (DictFactory.model (factory p)).
  Implicit Types (w next : state) (x y : Id) (what : projection).

  Definition exact_array_at k w x :=
    match payloads (sequence_part w) !! x with
    | Some (h,Published kind _) =>
        match k, kind with
        | ListPayload, ListPayload => bool_decide (sequence_class h = list_class p)
        | TuplePayload, TuplePayload => bool_decide (sequence_class h = tuple_class p)
        | _, _ => false
        end
    | _ => false
    end.

  Definition model : collection_model state Id Id := {|
    arrays := arrays base;
    entries := entries base;
    exact_dict := exact_dict base;
    exact_array := exact_array_at;
    materialize path x w observed r next :=
      match path with
      | Storage what => observed = w /\
          allocate (request p what) (memory_error (factory p)) x w r next
      | Method what => observed = w /\ invoke what x w r next
      | _ => materialize base path x w observed r next
      end;
    new_dict := new_dict base;
    detach := detach base;
    drop_entries := drop_entries base;
    build_set := build_set base;
    set_elements := set_elements base
  |}.

  Lemma vector_exact w jobs values next :
    prepare w (ContainerPlan.jobs (vector p jobs values)) = Some next ->
    exact_array_at ListPayload next (output p) = true.
  Proof.
    intros Hbuild. have Hh := proj2 (vector_recorded _ _ _ _ _ Hbuild). simpl in Hh.
    by rewrite /exact_array_at Hh /= bool_decide_true.
  Qed.

  Lemma payload_at what w x y :
    outcome p what w x = Returned y ->
    let next := final p what w x in
    exact_array_at ListPayload next y = true /\
    result_shape model (Storage what) x w y next.
  Proof.
    intros Hout next.
    destruct (snapshot _ _ _ _ _ Hout) as (rows & xs & ls & Hrows & -> & Hp & Hplan).
    split.
    - exact (vector_exact _ _ _ _ Hplan).
    - exists rows, ls. split; first exact Hrows. split.
      + exact (vector_visible _ _ _ _ _ Hplan).
      + destruct what; simpl in Hp; try by injection Hp as _ <-.
        destruct (tuples p (pairs p) rows) as [jobs|] eqn:Htuples; last discriminate.
        injection Hp as <- <-.
        exact (tuple_rows p jobs (pairs p) rows w next _ Htuples Hplan).
  Qed.

  Lemma storage_at what w x :
    effect_at (collect_call model (Project Dict what) x) w
      (outcome p what w x) (final p what w x).
  Proof.
    intros r next. split; first by intros (seen & [_ [-> ->]] & _).
    intros [-> ->]. exists w. split; first done.
    destruct (outcome p what w x) as [y|] eqn:Hr; last done.
    exact (proj2 (payload_at _ _ _ _ Hr)).
  Qed.

  Lemma mapping_at what w x :
    exact (factory p) w x = true ->
    effect_at (collect_call model (Project Mapping what) x) w
      (outcome p what w x) (final p what w x).
  Proof.
    intros Hexact r next. rewrite /collect_call /select_route.
    change (exact_dict model w x = true) in Hexact. rewrite Hexact.
    exact (storage_at what w x r next).
  Qed.

  Definition fallback what x : effect state Id Id :=
    λ w out last, invoke what x w out last /\
      match out with
      | Returned y => exact_array_at ListPayload last y = true
      | Raised _ => True
      end.

  Lemma method_call what w x out last :
    exact (factory p) w x = false ->
    collect_call model (Project Mapping what) x w out last <->
    fallback what x w out last.
  Proof.
    intros Hmethod. change (exact_dict model w x = false) in Hmethod.
    rewrite /collect_call /select_route Hmethod /fallback.
    split; [by intros (seen & [_ Hcall] & Hshape)|].
    intros [Hcall Hshape]. by exists w.
  Qed.

  Lemma callback_at what w x r next :
    exact (factory p) w x = false ->
    effect_at (invoke what x) w r next ->
    (∀ y, r = Returned y -> exact_array_at ListPayload next y = true) ->
    effect_at (collect_call model (Project Mapping what) x) w r next.
  Proof.
    intros Hmethod Hstep Hshape out last.
    rewrite method_call //. split.
    - intros [Hcall _]. by apply Hstep.
    - intros [-> ->]. split; [by apply Hstep|]. destruct r; [by apply Hshape|done].
  Qed.
End Dispatch.

(* One implementable family of overrides constructs an exact list from
   arbitrary references selected by the receiver. There is deliberately
   no item-pair requirement on an override of items(). *)
Section ListMethod.
  Context `{Countable Id}.
  Variable p : pool Id.
  Variable select : projection -> Id -> list Id.

  Definition method_plan what (_ : dictionary_world Id) x :=
    Some (vector p [] (select what x)).
  Definition list_method : method Id :=
    λ what, allocate (method_plan what) (memory_error (factory p)).

  Lemma list_shape what x w out last :
    list_method what x w out last -> fallback p list_method what x w out last.
  Proof.
    intros Hcall. split; first done. destruct Hcall as [-> ->].
    rewrite /answer /selected /after. destruct (choose (method_plan what) w x)
      as [[b next]|] eqn:Hchoice; last done.
    apply choice in Hchoice as [[= <-] Hbuild]. exact (vector_exact _ _ _ _ _ Hbuild).
  Qed.
End ListMethod.
