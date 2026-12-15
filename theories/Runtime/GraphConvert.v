From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed Collections SequenceIterator
  SequenceStorage GraphCollection GraphCollectionAPI GraphIndex GraphCopy GraphSplice.

Section Dispatch.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Implicit Types (w after : state) (x y : Id) (k : array_kind)
    (xs : list Id) (cmd : copy_request Id) (op : collect) (path : route).

  (* IterateList includes the built-in path in list.extend. CopyList
     also serves PyList_AsTuple and accepts non-exact list rows. *)
  Definition shortcut path w x : option (copy_request Id) :=
    match path with
    | IterateList => request empty ListPayload <$> exact_input cfg w x
    | CopyList => request empty TuplePayload <$> contents table ListPayload w x
    | _ => None
    end.

  Variable base : collection_model state Id Id.

  Definition dispatch path x w seen out after :=
    match shortcut path w x with
    | Some cmd => seen = w /\ (out,after) = run_copy w cmd
    | None => materialize base path x w seen out after
    end.

  Definition model : collection_model state Id Id := {|
    arrays := table; entries := entries base; exact_dict := exact_dict base;
    exact_array := exact cfg; materialize := dispatch;
    new_dict := new_dict base; detach := detach base; drop_entries := drop_entries base;
    build_set := build_set base; set_elements := set_elements base
  |}.

  Definition choose op w x :=
    match select_route model op w x with
    | None => Some (RetainResult x)
    | Some path => shortcut path w x
    end.

  Lemma reused op w x :
    select_route model op w x = None -> exact cfg TuplePayload w x = true.
  Proof.
    destruct op as [[] what| | | |]; try discriminate.
    - cbn [select_route]. by destruct (exact_dict model w x).
    - cbn [select_route model exact_array].
      destruct (exact cfg TuplePayload w x); first done.
      by destruct (exact cfg ListPayload w x).
  Qed.

  Lemma valid_choice op w x cmd :
    consistent (graph w) -> heap_closed (heap w) -> cached cfg empty w ->
    choose op w x = Some cmd -> valid w cmd.
  Proof.
    intros Hok Hclosed Hcache. rewrite /choose.
    destruct (select_route model op w x) as [path|] eqn:Hroute; last first.
    { intros [= <-].
      destruct (visible_exact cfg TuplePayload w x (reused op w x Hroute)) as (xs & Hxs).
      exact (contents_present cfg w TuplePayload x xs Hok Hxs). }
    destruct path; try discriminate; rewrite /shortcut.
    - destruct (exact_input cfg w x) as [xs|] eqn:Hxs; last discriminate.
      intros [= <-]. apply (valid_request cfg empty w ListPayload xs Hok Hcache).
      exact (exact_live cfg w x xs Hok Hclosed Hxs).
    - destruct (contents table ListPayload w x) as [xs|] eqn:Hxs; last discriminate.
      intros [= <-]. apply (valid_request cfg empty w TuplePayload xs Hok Hcache).
      exact (contents_live cfg ListPayload w x xs Hok Hclosed Hxs).
  Qed.

  Lemma shape path w x cmd y after :
    cached cfg empty w -> shortcut path w x = Some cmd ->
    (Returned y,after) = run_copy w cmd -> result_shape model path x w y after.
  Proof.
    intros Hcache. destruct path; try discriminate; rewrite /shortcut.
    - destruct (exact_input cfg w x) as [xs|] eqn:Hxs; last discriminate.
      intros [= <-] Hreply.
      have Hout := result_exact cfg empty w ListPayload xs y Hcache.
      rewrite -Hreply in Hout. by apply Hout.
    - destruct (contents table ListPayload w x) as [xs|] eqn:Hxs; last discriminate.
      intros [= <-] Hreply. exists xs. split; first done.
      have Hout := result_contents cfg empty w TuplePayload xs y Hcache.
      rewrite -Hreply in Hout. by apply Hout.
  Qed.

  Lemma computed op w x cmd out after :
    cached cfg empty w -> choose op w x = Some cmd ->
    collect_call model op x w out after <-> (out,after) = run_copy w cmd.
  Proof.
    intros Hcache. rewrite /collect_call /choose.
    destruct (select_route model op w x) as [path|] eqn:Hroute; last first.
    { intros [= <-]. split; [by intros [-> ->]|by intros [= -> ->]]. }
    cbn [materialize model]. rewrite /dispatch.
    destruct (shortcut path w x) as [selected|] eqn:Hchoice; last discriminate.
    intros [= <-]. split; first by intros (seen & [_ Hrun] & _).
    intros Hrun. exists w. split; first done. destruct out as [y|e]; last done.
    exact (shape path w x selected y after Hcache Hchoice Hrun).
  Qed.

  Lemma list_tuple w x xs :
    contents table ListPayload w x = Some xs ->
    choose ListTuple w x = Some (request empty TuplePayload xs).
  Proof. intros Hxs. by rewrite /choose /select_route /shortcut Hxs. Qed.

  (* Only inputs outside the exact built-in cases use the converter.
     The converter can choose a later snapshot or run arbitrary code. *)
  Definition path_for k :=
    match k with ListPayload => IterateList | TuplePayload => IterateTuple end.

  Definition iterated k x w out after :=
    exists seen, materialize base (path_for k) x w seen out after /\
      match out with Returned y => exact cfg k after y = true | Raised _ => True end.

  Lemma iterate_route k w x :
    choose (sequence_op k) w x = None ->
    select_route model (sequence_op k) w x = Some (path_for k).
  Proof.
    destruct k; first done.
    unfold choose. cbn [sequence_op select_route model exact_array].
    destruct (exact cfg TuplePayload w x); first discriminate.
    destruct (exact cfg ListPayload w x) eqn:Hx; last done.
    destruct (visible_exact cfg ListPayload w x Hx) as (xs & Hxs).
    by rewrite /shortcut Hxs.
  Qed.

  Lemma fallback k w x out after :
    choose (sequence_op k) w x = None ->
    collect_call model (sequence_op k) x w out after <-> iterated k x w out after.
  Proof.
    intros Hnone. have Hpath := iterate_route k w x Hnone.
    rewrite /choose Hpath in Hnone. rewrite /collect_call Hpath.
    cbn [materialize model]. rewrite /dispatch Hnone. by destruct k.
  Qed.
End Dispatch.
