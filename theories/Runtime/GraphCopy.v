From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage SequenceProducts
  GraphCollection GraphCollectionAPI GraphList.
Import ListNotations.

Inductive copy_request (Id : Type) :=
| RetainResult (x : Id)
| NewPayload (k : array_kind) (items : list Id)
| ReportError (e : Id).
Arguments RetainResult {Id} _.
Arguments NewPayload {Id} _ _.
Arguments ReportError {Id} _.

Section Copy.
  Context `{Countable Id}.
  Variable cfg : collection_config Id.
  Local Notation state := (queue_state Id).
  Local Notation ops := (operations cfg).
  Local Notation table := (storage cfg).
  Implicit Types (w : state) (x y : Id) (k : array_kind) (xs later : list Id)
    (cmd : copy_request Id).

  (* The new row can be built from any live items. The iterator's
     current and retained roots do not move. *)
  Definition publish w k xs y later :=
    QueueState (copied ops (graph w) k y xs) (waiting w) (retained w) later.

  Definition valid w cmd :=
    match cmd with
    | RetainResult x | ReportError x => live (heap w) x
    | NewPayload _ xs => items_live (graph w) xs
    end.

  Definition perform w cmd : api_result Id Id * state :=
    match cmd with
    | RetainResult x => (Returned x,w)
    | ReportError e => (Raised e,w)
    | NewPayload k xs =>
        match spare w with
        | [] => (Raised (memory cfg),w)
        | y :: later => (Returned y,publish w k xs y later)
        end
    end.

  Lemma safe_publish w k xs y later :
    safe cfg w -> spare w = y :: later -> safe cfg (publish w k xs y later).
  Proof.
    intros Hsafe Hspare.
    let source := constr:(QueueState (graph w) xs (retained w) (spare w)) in
    have Hok : safe cfg source by destruct Hsafe; constructor.
    destruct (safe_commit cfg _ k y later Hok Hspare). by constructor.
  Qed.

  Lemma safe_result w cmd :
    safe cfg w -> safe cfg (perform w cmd).2.
  Proof.
    intros Hsafe. destruct cmd as [x|k xs|e]; try done. rewrite /perform.
    destruct (spare w) as [|y later] eqn:Hspare; first done. by apply safe_publish.
  Qed.

  Lemma queue_stable w cmd :
    waiting (perform w cmd).2 = waiting w /\ retained (perform w cmd).2 = retained w.
  Proof. destruct cmd; rewrite /perform; try done. by destruct (spare w). Qed.

  Lemma old_row w cmd x entry :
    safe cfg w -> consistent (graph w) ->
    payloads (graph w) !! x = Some entry ->
    payloads (graph (perform w cmd).2) !! x = Some entry.
  Proof.
    intros Hsafe Hok Hrow. destruct cmd as [z|k xs|e]; try done. rewrite /perform.
    destruct (spare w) as [|y later] eqn:Hspare; first done.
    have Habs := fresh_row w y Hok (fresh cfg w y later Hsafe Hspare).
    have Hne : y ≠ x by intros ->; congruence.
    by rewrite /publish /copied /put_payload /= lookup_insert_ne.
  Qed.

  Lemma issued w cmd y :
    valid w cmd -> (perform w cmd).1 = Returned y ->
    live (heap (perform w cmd).2) y.
  Proof.
    destruct cmd as [x|k xs|e]; rewrite /perform.
    - by intros Hx [= <-].
    - destruct (spare w) as [|z later]; first discriminate.
      intros _ [= <-]. eexists. by rewrite /object_at /heap /= lookup_insert_eq.
    - discriminate.
  Qed.

  Lemma new_contents w k xs y later :
    contents table k (publish w k xs y later) y = Some xs.
  Proof.
    exact (stored_contents ops _ _ _ _ (copied_values ops (graph w) k y xs)).
  Qed.

  Lemma contents_present w k x xs :
    consistent (graph w) -> contents table k w x = Some xs -> live (heap w) x.
  Proof.
    intros Hok. rewrite /storage /storage_contents /=.
    destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow; last discriminate.
    intros _. eexists. by apply Hok.
  Qed.

  Lemma old_contents w cmd k x xs :
    safe cfg w -> consistent (graph w) -> contents table k w x = Some xs ->
    contents table k (perform w cmd).2 x = Some xs.
  Proof.
    intros Hsafe Hok. rewrite /storage /storage_contents /=.
    destruct (payloads (graph w) !! x) as [[h phase]|] eqn:Hrow; last discriminate.
    by rewrite (old_row w cmd x _ Hsafe Hok Hrow).
  Qed.

  Lemma new_exact w k xs y later :
    exact cfg k (publish w k xs y later) y = true.
  Proof.
    rewrite /exact /publish /copied /= lookup_insert_eq /=.
    by destruct k; rewrite /= bool_decide_true.
  Qed.

  Lemma new_distinct w k xs x y :
    safe cfg w -> live (heap w) x ->
    (perform w (NewPayload k xs)).1 = Returned y -> y ≠ x.
  Proof.
    intros Hsafe Hx. rewrite /perform. destruct (spare w) as [|z later] eqn:Hspare;
      first discriminate.
    intros [= <-]. exact (distinct_from_live w z x (fresh cfg w z later Hsafe Hspare) Hx).
  Qed.

  (* A runtime can register its canonical empty tuple. An allocation
     profile with no cache always constructs a new payload here. *)
  Variable empty : option Id.

  Definition cached w :=
    match empty with
    | Some y => exists h, payloads (graph w) !! y = Some (h,Published TuplePayload []) /\
        sequence_class h = family_class ops TuplePayload
    | None => True
    end.

  Definition request k xs :=
    match k,xs,empty with
    | TuplePayload,[],Some y => RetainResult y
    | _,_,_ => NewPayload k xs
    end.

  Lemma cached_after w cmd :
    safe cfg w -> consistent (graph w) -> cached w -> cached (perform w cmd).2.
  Proof.
    intros Hsafe Hok. rewrite /cached. destruct empty as [y|]; last done.
    intros (h & Hrow & Hclass). exists h. split; last done. by apply old_row.
  Qed.

  Lemma valid_request w k xs :
    consistent (graph w) -> cached w -> items_live (graph w) xs -> valid w (request k xs).
  Proof.
    intros Hok. rewrite /request /cached. destruct k,xs,empty; try done.
    intros (h & Hrow & _) _. eexists. by apply Hok.
  Qed.

  Lemma result_contents w k xs y :
    cached w -> (perform w (request k xs)).1 = Returned y ->
    contents table k (perform w (request k xs)).2 y = Some xs.
  Proof.
    have Hnew : forall j vs, (perform w (NewPayload j vs)).1 = Returned y ->
        contents table j (perform w (NewPayload j vs)).2 y = Some vs.
    { intros j vs. rewrite /perform. destruct (spare w); first discriminate.
      intros [= <-]. apply new_contents. }
    rewrite /request /cached. destruct k,xs,empty; try by intros _; apply Hnew.
    intros (h & Hrow & _) [= <-]. exact (public_contents ops _ _ _ _ _ Hrow).
  Qed.

  Lemma result_exact w k xs y :
    cached w -> (perform w (request k xs)).1 = Returned y ->
    exact cfg k (perform w (request k xs)).2 y = true.
  Proof.
    have Hnew : forall j vs, (perform w (NewPayload j vs)).1 = Returned y ->
        exact cfg j (perform w (NewPayload j vs)).2 y = true.
    { intros j vs. rewrite /perform. destruct (spare w); first discriminate.
      intros [= <-]. apply new_exact. }
    rewrite /request /cached. destruct k,xs,empty; try by intros _; apply Hnew.
    intros (h & Hrow & Hclass) [= <-]. by rewrite /exact /= Hrow /= bool_decide_true.
  Qed.
End Copy.
