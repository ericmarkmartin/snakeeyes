From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed Slices SequenceStorage
  SequenceSplice GraphCollection GraphCollectionAPI GraphIndex GraphCopy.
Local Open Scope bool_scope.

Section Read.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Local Notation state := (queue_state Id).
  Local Notation table := (storage cfg).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Implicit Types (w after : state) (x y : Id) (k : array_kind)
    (xs : list Id) (i j : Z).

  Definition whole k w x xs i j :=
    (match k with ListPayload => false | TuplePayload => exact cfg TuplePayload w x end)
      && (i <=? 0)%Z && (Z.of_nat (length xs) <=? j)%Z.

  Definition command k w x xs i j :=
    if whole k w x xs i j then RetainResult x
    else request empty k (segment xs i j).

  Definition decode k w (args : Id * Z * Z) :=
    (λ xs, command k w args.1.1 xs args.1.2 args.2) <$> contents table k w args.1.1.

  Lemma select k w x xs i j :
    contents table k w x = Some xs ->
    decode k w (x,i,j) = Some (command k w x xs i j).
  Proof. intros Hxs. unfold decode. cbn [fst snd]. by rewrite Hxs. Qed.

  Lemma valid_command k w x xs i j :
    consistent (graph w) -> heap_closed (heap w) -> cached cfg empty w ->
    contents table k w x = Some xs -> valid w (command k w x xs i j).
  Proof.
    intros Hok Hclosed Hcached Hxs.
    rewrite /command. destruct (whole k w x xs i j).
    - exact (contents_present cfg w k x xs Hok Hxs).
    - apply (valid_request cfg empty w _ _ Hok Hcached).
      intros y Hy. apply (contents_live cfg k w x xs Hok Hclosed Hxs).
      by eapply removed_member.
  Qed.

  Variable base : slice_model state Id Id.
  Definition model : slice_model state Id Id := {|
    arrays := table; new_slice := new_slice base; is_slice := is_slice base;
    exact_tuple := exact cfg TuplePayload;
    copy_segment k _ xs w out after := (out,after) = run_copy w (request empty k xs);
    subscript := subscript base; assign_slice := assign_slice base;
    prepare := prepare base; resize_error := resize_error base; cleanup := cleanup base
  |}.

  Lemma computed k w x xs i j out after :
    cached cfg empty w -> contents table k w x = Some xs ->
    slice_get model (PayloadSlice k) x i j w out after <->
    (out,after) = run_copy w (command k w x xs i j).
  Proof.
    intros Hcached Hxs. unfold slice_get. cbn [arrays exact_tuple copy_segment].
    rewrite Hxs /command /whole.
    destruct ((match k with ListPayload => false | TuplePayload => exact cfg TuplePayload w x end)
      && (i <=? 0)%Z && (Z.of_nat (length xs) <=? j)%Z) eqn:Hwhole.
    - split.
      + intros (ys & [= <-] & Hrecord). rewrite Hwhole in Hrecord. by destruct Hrecord as [-> ->].
      + intros [= -> ->]. exists xs. by rewrite Hwhole.
    - split.
      + intros (ys & [= <-] & Hrecord). rewrite Hwhole in Hrecord. by destruct Hrecord.
      + intros Hstep. exists xs. rewrite Hwhole. split; first done. split; first done.
        destruct out as [y|e]; last done.
        have Hrecord := result_contents cfg empty w k (segment xs i j) y Hcached.
        by rewrite -Hstep in Hrecord; apply Hrecord.
  Qed.
End Read.
