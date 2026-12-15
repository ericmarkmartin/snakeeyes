From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictWalk DictStorage GraphCursor ContainerAllocation ContainerPlan PlannedShapes
  DictFactory.

Record pool (Id : Type) := Pool {
  factory : config Id;
  output : Id;
  list_class : Id;
  tuple_class : Id;
  pairs : list Id
}.
Arguments Pool {Id} _ _ _ _ _.
Arguments factory {Id} _.
Arguments output {Id} _.
Arguments list_class {Id} _.
Arguments tuple_class {Id} _.
Arguments pairs {Id} _.

Section Plan.
  Context `{Countable Id}.
  Variable p : pool Id.
  Local Notation state := (dictionary_world Id).
  Implicit Types (w next : state) (xs : list (allocation Id)) (ls : list Id)
    (rows : list (Id * Id)) (what : projection) (x : Id).

  Definition row x (kv : Id * Id) :=
    Allocate x (tuple_class p) (Elements TuplePayload [kv.1;kv.2]).

  Fixpoint tuples ls rows : option (list (allocation Id)) :=
    match rows, ls with
    | [], _ => Some []
    | _ :: _, [] => None
    | kv :: rest, hd :: tail => cons (row hd kv) <$> tuples tail rest
    end.

  Definition vector xs ls :=
    Plan xs (Allocate (output p) (list_class p) (Elements ListPayload ls)).

  Definition project what rows :=
    match what with
    | Keys => Some (vector [] (map fst rows))
    | Values => Some (vector [] (map snd rows))
    | Items => (λ xs, vector xs (address <$> xs)) <$> tuples (pairs p) rows
    end.
  Definition request what w x := stored_entries w x ≫= project what.
  Definition outcome what := answer (request what) (memory_error (factory p)).
  Definition final what := after (request what).

  Lemma tuple_rows xs ls rows w next extra :
    tuples ls rows = Some xs -> prepare w (xs ++ extra) = Some next ->
    Forall2 (λ (kv : Id * Id) pair,
      storage_contents TuplePayload (sequence_part next) pair = Some [kv.1;kv.2])
      rows (address <$> xs).
  Proof.
    revert w xs ls. induction rows as [|kv rows IH]; intros w xs [|hd tail] Hrows Hready;
      try (injection Hrows as <-; constructor); first discriminate.
    simpl in Hrows. destruct (tuples tail rows) as [rest|] eqn:Hrest; last discriminate.
    injection Hrows as <-. constructor.
    - apply (PlannedShapes.payload _ _ (tuple_class p)).
      apply (prepared _ _ _ _ Hready). by left.
    - apply prepare_step in Hready as [_ Hmore]. exact (IH _ _ _ Hrest Hmore).
  Qed.

  Lemma vector_recorded xs ls w next :
    prepare w (jobs (vector xs ls)) = Some next ->
    recorded next (result (vector xs ls)).
  Proof.
    intros Hbuild. apply (prepared _ _ _ _ Hbuild).
    rewrite /jobs elem_of_app. by right; left.
  Qed.

  Lemma vector_visible xs ls w next :
    prepare w (jobs (vector xs ls)) = Some next ->
    storage_contents ListPayload (sequence_part next) (output p) = Some ls.
  Proof.
    intros Hbuild. apply (PlannedShapes.payload _ _ (list_class p)).
    exact (vector_recorded _ _ _ _ Hbuild).
  Qed.

  Lemma snapshot what w x y :
    outcome what w x = Returned y ->
    ∃ rows xs ls,
      stored_entries w x = Some rows /\ y = output p /\
      project what rows = Some (vector xs ls) /\
      prepare w (jobs (vector xs ls)) = Some (final what w x).
  Proof.
    rewrite /outcome /answer /selected. destruct (choose (request what) w x)
      as [[b later]|] eqn:Hchoice; last discriminate.
    intros [= <-]. rewrite /final /after Hchoice.
    apply choice in Hchoice as [Hrequest Hbuild]. rewrite /request in Hrequest.
    destruct (stored_entries w x) as [rows|] eqn:Hentries; last discriminate.
    exists rows. destruct what; simpl in Hrequest.
    - injection Hrequest as <-. by exists [], (map fst rows).
    - injection Hrequest as <-. by exists [], (map snd rows).
    - rewrite /project. destruct (tuples (pairs p) rows) as [xs|]; last discriminate.
      injection Hrequest as <-. by exists xs, (address <$> xs).
  Qed.

  Lemma uncommitted what w x e :
    outcome what w x = Raised e ->
    e = memory_error (factory p) /\ final what w x = w.
  Proof.
    rewrite /outcome /answer /selected /final /after.
    destruct (choose (request what) w x) as [[b later]|]; first discriminate.
    by intros [= <-].
  Qed.
End Plan.
