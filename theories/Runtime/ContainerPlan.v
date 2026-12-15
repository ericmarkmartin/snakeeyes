From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects
  SequenceStorage DictStorage ContainerAllocation.

(* Allocate prerequisite objects first, then a result that may contain
   edges to them. Failed preflight leaves the entire source world intact. *)
Record plan (Id : Type) := Plan {
  prerequisites : list (allocation Id);
  result : allocation Id
}.
Arguments Plan {Id} _ _.
Arguments prerequisites {Id} _.
Arguments result {Id} _.

Section Plan.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (w mid next : state) (b : plan Id) (xs ys : list (allocation Id)).

  Definition jobs b := prerequisites b ++ [result b].

  Lemma prepare_append w xs ys :
    prepare w (xs ++ ys) = (prepare w xs ≫= λ mid, prepare mid ys).
  Proof.
    revert w. induction xs as [|a xs IH]; intros w; first done.
    simpl. destruct (available w a); [apply IH|done].
  Qed.

  Lemma prepare_one w a next :
    prepare w [a] = Some next <-> ready w a /\ next = install w a.
  Proof. rewrite prepare_step /=. split; by intros [Hready [= ->]]. Qed.

  Lemma prepare_output w b next :
    prepare w (jobs b) = Some next ->
    ∃ mid, prepare w (prerequisites b) = Some mid /\
      ready mid (result b) /\ next = install mid (result b).
  Proof.
    rewrite /jobs prepare_append. destruct (prepare w (prerequisites b)) as [mid|];
      last discriminate. intros Hlast. exists mid. split; first done. by apply prepare_one.
  Qed.

  Lemma fresh_output w b next x :
    prepare w (jobs b) = Some next -> live (graph w) x -> address (result b) ≠ x.
  Proof.
    intros Hbuild Hlive <-.
    destruct (prepare_output _ _ _ Hbuild) as (mid & Hfirst & [Hfresh _] & _).
    destruct (prepare_live _ _ _ _ Hfirst Hlive) as [d Hd].
    rewrite /object_at Hfresh in Hd. discriminate.
  Qed.

  Lemma prepared_output w b next :
    prepare w (jobs b) = Some next ->
    object_at (graph next) (address (result b)) (descriptor (result b)).
  Proof.
    intros Hplan. destruct (prepare_output _ _ _ Hplan) as (mid & _ & _ & ->).
    apply installed.
  Qed.

  Lemma prepared_consistent w xs next :
    prepare w xs = Some next ->
    consistent (sequence_part w) -> dict_consistent w ->
    consistent (sequence_part next) /\ dict_consistent next.
  Proof.
    revert w. induction xs as [|a xs IH]; intros w Hplan Hseq Hd.
    - injection Hplan as <-. done.
    - apply prepare_step in Hplan as [Ha Hmore].
      have [Hseq' Hd'] := consistency w a Hseq Hd Ha. by apply (IH _ Hmore).
  Qed.

  Context {A : Type}.
  Variable describe : state -> A -> option (plan Id).
  Variable failed : Id.
  Implicit Types (req : A).

  Definition choose w req :=
    match describe w req with
    | Some b => (λ after, (b,after)) <$> prepare w (jobs b)
    | None => None
    end.
  Definition selected w req := fst <$> choose w req.
  Definition answer w req : api_result Id Id :=
    match selected w req with
    | Some b => Returned (address (result b))
    | None => Raised failed
    end.
  Definition after w req :=
    match choose w req with Some (_,next) => next | None => w end.
  Definition allocate req : effect state Id Id :=
    λ w r next, r = answer w req /\ next = after w req.

  Lemma choice w req b next :
    choose w req = Some (b,next) <->
      describe w req = Some b /\ prepare w (jobs b) = Some next.
  Proof.
    rewrite /choose. destruct (describe w req) as [batch|]; last first.
    { split; [discriminate|by intros [Hbad _]]. }
    destruct (prepare w (jobs batch)) as [later|] eqn:Hbuild.
    - split; [by intros [= <- <-]|]. intros [[= <-] Hnext].
      by rewrite Hbuild in Hnext; injection Hnext as ->.
    - split; first discriminate. intros [[= <-] Hnext]. by rewrite Hbuild in Hnext.
  Qed.

  Lemma selected_ready w req b :
    selected w req = Some b -> prepare w (jobs b) = Some (after w req).
  Proof.
    rewrite /selected /after. destruct (choose w req) as [[batch next]|] eqn:Hchoose;
      last discriminate. intros [= <-]. by apply choice in Hchoose as [_ Hnext].
  Qed.

  Lemma allocation_at w req :
    effect_at (allocate req) w (answer w req) (after w req).
  Proof. by intros. Qed.

  Lemma exhausted w req :
    choose w req = None -> answer w req = Raised failed /\ after w req = w.
  Proof. intros Hchoose. by rewrite /answer /selected /after Hchoose. Qed.

  Lemma result_live w req x :
    answer w req = Returned x -> live (graph (after w req)) x.
  Proof.
    rewrite /answer. destruct (selected w req) as [b|] eqn:Hselected; last discriminate.
    intros [= <-]. eexists. exact (prepared_output _ _ _ (selected_ready w req b Hselected)).
  Qed.
End Plan.
