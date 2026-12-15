From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace EffectProgram Indexed
  Collections SequenceIterator SequenceStorage HintExample ArrayDrainExample ArraySchedule
  GraphCollection GraphCollectionAPI GraphCopy GraphSplice GraphConvert.
Import ListNotations.

(* A closed example runtime with one queue-backed iterator. Inputs
   outside the built-in cases and that iterator have a configured
   acquisition error. GraphConvert also accepts open-world handlers. *)
Section Script.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Variable empty : option Id.
  Variable f : failure.
  Variable n : Length.length_value maximum.
  Variable refusal : Id -> obj.
  Local Notation state := (queue_state Id).
  Local Notation src := (source_id cfg).
  Local Notation run_copy := (GraphCopy.perform cfg).
  Local Notation drain := (GraphCollection.convert cfg f n).
  Implicit Types (w after : state) (x y : Id) (k : array_kind) (cmd : copy_request Id).

  (* A length hint larger than zero needs initial tuple space even
     when there are no yields. A successful trim to zero can return
     the cache without publishing that provisional allocation. *)
  Definition empty_route k w :=
    match k, waiting w, empty, forecast f n k 0 with
    | TuplePayload, [], Some _, None =>
        match spare w with [] => Nat.eqb (slots k n) 0 | _ => true end
    | _,_,_,_ => false
    end.

  Definition blocked k w x :=
    match k,spare w with
    | ListPayload,[] => memory cfg
    | _,_ => report cfg (refusal x)
    end.

  Definition plan k w x :=
    if bool_decide (x = src) then
      if empty_route k w then Some (request empty k []) else None
    else Some (ReportError (blocked k w x)).

  Definition iterate k x : program state Id Id := λ w,
    match plan k w x with
    | Some cmd => run_copy w cmd
    | None => drain k w
    end.

  Lemma valid_plan k w x cmd :
    safe cfg w -> consistent (graph w) -> cached cfg empty w ->
    plan k w x = Some cmd -> valid w cmd.
  Proof.
    intros Hsafe Hok Hcache. rewrite /plan. destruct (bool_decide _).
    - destruct (empty_route k w); last discriminate.
      intros [= <-]. apply (valid_request cfg empty w k [] Hok Hcache).
      intros y Hy. set_solver.
    - intros [= <-]. rewrite /blocked. destruct k,(spare w);
        try exact (memory_live _ _ Hsafe); exact (fault_live _ _ Hsafe (refusal x)).
  Qed.

  Lemma cached_drain k w :
    safe cfg w -> consistent (graph w) -> cached cfg empty w ->
    cached cfg empty (drain k w).2.
  Proof.
    intros Hsafe Hok. rewrite /cached. destruct empty as [y|]; last done.
    intros (h & Hrow & Hclass).
    have Hy : live (heap w) y by eexists; apply Hok.
    exists h. by rewrite (proj2 (occurrence_preserved cfg w f n k y Hsafe Hy)).
  Qed.

  Lemma cached_iterate k w x :
    safe cfg w -> consistent (graph w) -> cached cfg empty w ->
    cached cfg empty (iterate k x w).2.
  Proof.
    intros Hsafe Hok Hcache. rewrite /iterate. destruct (plan k w x);
      [by apply cached_after|by apply cached_drain].
  Qed.

  Lemma iter_shape k w x y :
    cached cfg empty w -> (iterate k x w).1 = Returned y ->
    exact cfg k (iterate k x w).2 y = true.
  Proof.
    intros Hcache. rewrite /iterate /plan.
    destruct (bool_decide _); last discriminate.
    destruct (empty_route k w); first by apply result_exact.
    intros Hout. have Hshape := GraphCollectionAPI.shape cfg f n w k.
    by rewrite Hout in Hshape.
  Qed.

  Variable base : collection_model state Id Id.

  Definition from_queue : collection_model state Id Id := {|
    arrays := storage cfg; entries := entries base; exact_dict := exact_dict base;
    exact_array := exact cfg;
    materialize path x w seen out after :=
      match path with
      | IterateList => seen = w /\ related (iterate ListPayload x) w out after
      | IterateTuple => seen = w /\ related (iterate TuplePayload x) w out after
      | _ => materialize base path x w seen out after
      end;
    new_dict := new_dict base; detach := detach base; drop_entries := drop_entries base;
    build_set := build_set base; set_elements := set_elements base
  |}.
  Definition model := GraphConvert.model cfg empty from_queue.
  Local Notation pick k := (choose cfg empty from_queue (sequence_op k)).
  Local Notation call k := (collect_call model (sequence_op k)).

  Definition compute k x : program state Id Id := λ w,
    match pick k w x with
    | Some cmd => run_copy w cmd
    | None => iterate k x w
    end.

  Lemma iterated_at k x w :
    cached cfg empty w -> pick k w x = None ->
    effect_at (call k x) w (iterate k x w).1 (iterate k x w).2.
  Proof.
    intros Hcache Hnone out after.
    rewrite (fallback cfg empty from_queue k w x out after Hnone).
    have Hshape := iter_shape k w x.
    destruct k; cbn [iterated path_for from_queue materialize].
    all: split; first by intros (seen & [_ Hstep] & _).
    all: intros [-> ->]; exists w; split; first done.
    all: destruct (iterate _ x w).1 eqn:Hout; [by apply Hshape|done].
  Qed.

  Lemma computed k x w :
    cached cfg empty w -> effect_at (call k x) w (compute k x w).1 (compute k x w).2.
  Proof.
    intros Hcache. rewrite /compute. destruct (pick k w x) as [cmd|] eqn:Hpick;
      last by apply iterated_at.
    intros out after. rewrite (GraphConvert.computed cfg empty from_queue (sequence_op k)
      w x cmd _ _ Hcache Hpick).
    destruct (run_copy w cmd). split; [by intros [= -> ->]|by intros [-> ->]].
  Qed.

  (* The list result always has exact built-in shape, independently
     of cache registration. This is used after iterator cleanup. *)
  Lemma list_shape x w y after :
    compute ListPayload x w = (Returned y,after) -> exact cfg ListPayload after y = true.
  Proof.
    change (match shortcut cfg empty IterateList w x with
      | Some cmd => run_copy w cmd | None => iterate ListPayload x w end = (Returned y,after) -> exact cfg ListPayload after y = true).
    rewrite /shortcut. destruct (exact_input cfg w x) as [xs|].
    - change (run_copy w (NewPayload ListPayload xs) = (Returned y,after) -> exact cfg ListPayload after y = true).
      rewrite /GraphCopy.perform. destruct (spare w); first discriminate.
      intros [= <- <-]. apply new_exact.
    - rewrite /iterate /plan. destruct (bool_decide _); last discriminate.
      change (drain ListPayload w = (Returned y,after) -> exact cfg ListPayload after y = true).
      intros Hout. have Hshape := GraphCollectionAPI.shape cfg f n w ListPayload.
      by rewrite Hout in Hshape.
  Qed.
End Script.
