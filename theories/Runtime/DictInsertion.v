From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop DictWalk.
From SnakeEyes.Runtime Require Import Collections DictTransfer PopulateSet.

(* CPython 3.13's exact-dictionary path reserves room for the source
   population before walking it. Reservation and each individual
   insertion can fail while the destination is still unpublished.
   The supports predicate allows a backend to implement a narrower
   domain, e.g. a fixed hash and a bounded layout. *)
Record insertion_model (W O H E : Type) := InsertionModel {
  dictionary : dictionary_view W O H;
  supports : W -> O -> Prop;
  put_key : O -> O -> H -> effect W unit E;
  ensure : O -> O -> effect W unit E;
  allocate : bool -> effect W O E;
  release : O -> option E -> W -> W -> Prop;
  track : bool -> O -> W -> W -> Prop
}.
Arguments InsertionModel {W O H E} _ _ _ _ _ _ _.
Arguments supports {W O H E} _.
Arguments dictionary {W O H E} _.
Arguments put_key {W O H E} _.
Arguments ensure {W O H E} _.
Arguments allocate {W O H E} _.
Arguments release {W O H E} _.
Arguments track {W O H E} _.

Section Exact.
  Context {W O H E : Type}.
  Variable m : insertion_model W O H E.
  Variable base : collection_model W O E.
  Local Notation copy := (transfer (dictionary m) (put_key m)).
  Local Notation reserve := (ensure m).
  Local Notation alloc := (allocate m).
  Local Notation drop := (release m).
  Implicit Types (w before mid ready done after : W) (x src : O) (frozen : bool).

  Definition fill x src := chain (reserve x src) (λ _, copy x src).
  Definition population :=
    PopulationModel (λ b w src, exact_dict b w src = true /\ supports m w src)
      fill drop alloc (track m).
  Definition dictionary_factory := population_factory population base.
  Local Notation call frozen src := (set_call dictionary_factory frozen (Some src)).
  Local Notation seal := (sealed population base).

  Definition prepared w x src :=
    exists before, admitted population base before x src /\ reserve x src before (Returned tt) w.

  Lemma reserve_failed frozen src w x mid e failed after :
    effect_at (alloc frozen) w (Returned x) mid ->
    exact_dict base mid src = true /\ supports m mid src ->
    effect_at (reserve x src) mid (Raised e) failed ->
    (forall last, drop x (Some e) failed last <-> last = after) ->
    effect_at (call frozen src) w (Raised e) after.
  Proof.
    intros Halloc Hdict Hreserve Hdrop.
    exact (PopulateSet.failure_at population base _ _ _ _ _ _ _ _ Halloc Hdict
      (chain_error_at _ _ _ _ _ Hreserve) Hdrop).
  Qed.

  Lemma insertion_failed frozen src w x mid ready e failed after :
    effect_at (alloc frozen) w (Returned x) mid ->
    exact_dict base mid src = true /\ supports m mid src ->
    effect_at (reserve x src) mid (Returned tt) ready ->
    effect_at (copy x src) ready (Raised e) failed ->
    (forall last, drop x (Some e) failed last <-> last = after) ->
    effect_at (call frozen src) w (Raised e) after.
  Proof.
    intros Halloc Hdict Hreserve Hcopy Hdrop.
    exact (PopulateSet.failure_at population base _ _ _ _ _ _ _ _ Halloc Hdict
      (chain_success_at _ _ _ _ _ _ _ Hreserve Hcopy) Hdrop).
  Qed.

  Lemma completed frozen src w x mid ready done after :
    effect_at (alloc frozen) w (Returned x) mid ->
    exact_dict base mid src = true /\ supports m mid src ->
    effect_at (reserve x src) mid (Returned tt) ready ->
    effect_at (copy x src) ready (Returned tt) done ->
    (forall last, seal frozen x done last <-> last = after) ->
    effect_at (call frozen src) w (Returned x) after.
  Proof.
    intros Halloc Hdict Hreserve Hcopy Hseal.
    exact (PopulateSet.success_at population base _ _ _ _ _ _ _ Halloc Hdict
      (chain_success_at _ _ _ _ _ _ _ Hreserve Hcopy) Hseal).
  Qed.
End Exact.
