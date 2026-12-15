From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Collections.

(* Allocate an untracked destination before dispatching on the source.
   A successful constructor tracks the destination after population.
   Each failure path instead drops the temporary destination if present. *)
Record population_model (W O E : Type) := PopulationModel {
  accepts : collection_model W O E -> W -> O -> Prop;
  populate : O -> O -> effect W unit E;
  release : O -> option E -> W -> W -> Prop;
  allocate : bool -> effect W O E;
  track : bool -> O -> W -> W -> Prop
}.
Arguments PopulationModel {W O E} _ _ _ _ _.
Arguments accepts {W O E} _.
Arguments populate {W O E} _.
Arguments release {W O E} _.
Arguments allocate {W O E} _.
Arguments track {W O E} _.

Section Factory.
  Context {W O E : Type}.
  Variable m : population_model W O E.
  Variable base : collection_model W O E.
  Implicit Types (src x : O) (frozen : bool) (w mid after : W) (e : E).
  Local Notation alloc := (allocate m).
  Local Notation fill := (populate m).
  Local Notation drop := (release m).

  Local Notation accepted := (accepts m base).

  (* The branch condition is observed in the allocation's result world.
     One call may use the restricted profile only if every successful
     allocation from that entry state selects this path. *)
  Definition eligible frozen src w :=
    forall x mid, alloc frozen w (Returned x) mid -> accepted mid src.
  Definition admitted w x src :=
    accepted w src /\ exists frozen before, alloc frozen before (Returned x) w.
  Definition sealed frozen x w after :=
    track m frozen x w after /\ exists xs, set_elements base frozen after x = Some xs.

  Definition finish frozen src x : effect W O E :=
    λ w out after, exists result mid, fill x src w result mid /\
      match result with
      | Returned _ => sealed frozen x mid after /\ out = Returned x
      | Raised e => drop x (Some e) mid after /\ out = Raised e
      end.
  Definition build frozen src := chain (alloc frozen) (finish frozen src).

  Definition select frozen (input : option O) : effect W O E :=
    λ w out after, match input with
    | None => build_set base frozen input w out after
    | Some src => (eligible frozen src w /\ build frozen src w out after) \/
                  (~eligible frozen src w /\ build_set base frozen input w out after)
    end.

  Definition population_factory : collection_model W O E := {|
    arrays := arrays base; entries := entries base; exact_dict := exact_dict base;
    exact_array := exact_array base; materialize := materialize base;
    new_dict := new_dict base; detach := detach base; drop_entries := drop_entries base;
    build_set := select; set_elements := set_elements base
  |}.

  Lemma shape frozen src w x after :
    build frozen src w (Returned x) after ->
    exists xs, set_elements base frozen after x = Some xs.
  Proof.
    intros ([y|e] & mid & Halloc & Hnext); last by destruct Hnext as [He _].
    destruct Hnext as ([u|e] & last & Hfill & Hseal); last by destruct Hseal as [_ He].
    by destruct Hseal as [[Htrack Hshape] He]; injection He as ->.
  Qed.

  Lemma accepted_call frozen src w out after :
    eligible frozen src w ->
    set_call population_factory frozen (Some src) w out after <-> build frozen src w out after.
  Proof.
    intros Hbranch. split.
    - intros [[[_ Hrun]|[Hbad _]] _]; [exact Hrun|by destruct (Hbad Hbranch)].
    - intros Hrun. split; first by left. destruct out as [x|e]; last done.
      destruct (shape _ _ _ _ _ Hrun) as [xs Hxs]. exists xs. by split; last discriminate.
  Qed.

  Lemma fallback frozen src w out after :
    ~ eligible frozen src w ->
    set_call population_factory frozen (Some src) w out after <->
    set_call base frozen (Some src) w out after.
  Proof.
    intros Hbranch. split.
    - intros [[[Hbad _]|[_ Hrun]] Hshape]; [by destruct (Hbranch Hbad)|by split].
    - intros [Hrun Hshape]. split; [by right|exact Hshape].
  Qed.

  Lemma null_call frozen w out after :
    set_call population_factory frozen None w out after <-> set_call base frozen None w out after.
  Proof. by split. Qed.

  Lemma alloc_error_at frozen src w e mid :
    effect_at (alloc frozen) w (Raised e) mid ->
    effect_at (set_call population_factory frozen (Some src)) w (Raised e) mid.
  Proof.
    intros Halloc out after. have Hbranch : eligible frozen src w.
    { intros x first H. by apply Halloc in H as [He _]. }
    rewrite (accepted_call _ _ _ _ _ Hbranch). by apply chain_error_at.
  Qed.

  Lemma fill_at frozen src w x mid out after :
    effect_at (alloc frozen) w (Returned x) mid -> accepted mid src ->
    effect_at (finish frozen src x) mid out after ->
    effect_at (set_call population_factory frozen (Some src)) w out after.
  Proof.
    intros Halloc Hbranch Hfinish reply last. have Heligible : eligible frozen src w.
    { intros y first H. by apply Halloc in H as [_ ->]. }
    rewrite (accepted_call _ _ _ _ _ Heligible).
    exact (chain_success_at _ _ _ _ _ _ _ Halloc Hfinish _ _).
  Qed.

  Lemma failure_at frozen src w x mid e failed after :
    effect_at (alloc frozen) w (Returned x) mid -> accepted mid src ->
    effect_at (fill x src) mid (Raised e) failed ->
    (forall last, drop x (Some e) failed last <-> last = after) ->
    effect_at (set_call population_factory frozen (Some src)) w (Raised e) after.
  Proof.
    intros Halloc Hbranch Hfail Hdrop. eapply fill_at; [exact Halloc|exact Hbranch|].
    intros out last. split.
    - intros (r & state & Hrun & Hfinish). apply Hfail in Hrun as [-> ->].
      destruct Hfinish as [Hrelease ->]. by apply Hdrop in Hrelease.
    - intros [-> ->]. exists (Raised e),failed. split; first by apply Hfail.
      split; first by apply Hdrop. done.
  Qed.

  Lemma success_at frozen src w x mid done after :
    effect_at (alloc frozen) w (Returned x) mid -> accepted mid src ->
    effect_at (fill x src) mid (Returned tt) done ->
    (forall last, sealed frozen x done last <-> last = after) ->
    effect_at (set_call population_factory frozen (Some src)) w (Returned x) after.
  Proof.
    intros Halloc Hbranch Hsuccess Hseal. eapply fill_at; [exact Halloc|exact Hbranch|].
    intros out last. split.
    - intros (r & state & Hrun & Hfinish). apply Hsuccess in Hrun as [-> ->].
      destruct Hfinish as [Htrack ->]. by apply Hseal in Htrack.
    - intros [-> ->]. exists (Returned tt),done. split; first by apply Hsuccess.
      split; first by apply Hseal. done.
  Qed.
End Factory.
