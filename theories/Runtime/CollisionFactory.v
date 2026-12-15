From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Objects Number
  Calls Comparison ComparisonTrace Mutation IdentityTable ProbeOrder HashProbe TableLookup
  SequenceStorage DictWalk DictStorage SetInsertion SetAdd SetRemoval SetStorage SetPrefix
  LinearSet LinearSearch LinearAdd.
From SnakeEyes.Runtime Require Import Collections SetFactory PopulateSet DictTransfer
  DictInsertion GraphTransfer DictCollision.

Record collision_profile (Id : Type) := CollisionProfile {
  set_types : set_classes Id;
  dict_type : Id;
  origin : Id;
  destination : Id;
  resident : Id;
  candidate : Id;
  distinct : resident <> candidate;
  memory_error : Id;
  truth_token : Id
}.
Arguments CollisionProfile {Id} _ _ _ _ _ _ _ _ _.
Arguments set_types {Id} _.
Arguments dict_type {Id} _.
Arguments origin {Id} _.
Arguments destination {Id} _.
Arguments resident {Id} _.
Arguments candidate {Id} _.
Arguments distinct {Id} _.
Arguments memory_error {Id} _.
Arguments truth_token {Id} _.

Section Factory.
  Context `{Countable Id} {maximum : Z}.
  Variable p : collision_profile Id.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Local Notation state := (set_world Id).
  Local Notation hash := (hash_value maximum).
  Local Notation classes := (set_types p).
  Local Notation cls := (dict_type p).
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation first := (resident p).
  Local Notation second := (candidate p).
  Local Notation exc := (memory_error p).
  Local Notation witness := (truth_token p).
  Local Notation test := (DictCollision.probes src mode witness common).
  Local Notation put := (after_hash test backend).
  Local Notation rows w := (physical w src).
  Local Notation good w := (LinearSet.valid common target w target).
  Local Notation here w := (table w target).
  Local Notation initial w := (DictCollision.initial common w target first).
  Local Notation final w := (DictCollision.final src mode common w target second).
  Local Notation allocated w frozen := (SetFactory.allocate classes target w frozen).
  Variable base : collection_model state Id Id.
  Implicit Types (w mid after : state) (frozen : bool) (x d k : Id) (pos j : Z).

  (* The two live cells following a hole collide. The remainder is
     arbitrary and disappears during the comparison. *)
  Definition shape w := exists u v suffix, rows w =
    None :: Some (first,u) :: Some (second,v) :: suffix.
  Definition input w d := d = src /\ shape w.
  Definition ready w := is_exact cls w src = true /\ shape w.
  Definition stored (_ : state) (_ : Id) (_ : Z) (_ : Id) := common.
  Local Notation view := (GraphTransfer.view stored).

  Definition graph : collection_model state Id Id := {|
    arrays := arrays base; Collections.entries := λ w, stored_entries (mapping w);
    exact_dict := is_exact cls; exact_array := exact_array base;
    materialize := materialize base; new_dict := new_dict base;
    Collections.detach := Collections.detach base; drop_entries := drop_entries base;
    build_set := build_set base; set_elements := elements classes
  |}.

  Definition alloc frozen := set_call (factory classes target exc graph) frozen None.
  Definition plan := InsertionModel view input put (λ _ _, succeed tt) alloc
    (λ _ _ w after, after = w) (λ _ _ w after, after = w).
  Definition model := dictionary_factory plan graph.
  Local Notation assigned := (DictInsertion.prepared plan graph).
  Local Notation reached := (DictTransfer.active view put assigned).
  Local Notation accepted := (PopulateSet.eligible (DictInsertion.population plan) graph).

  Lemma allocated_at frozen w x mid :
    alloc frozen w (Returned x) mid -> x = target /\ mid = allocated w frozen.
  Proof.
    rewrite /alloc /set_call /= /construct. case_bool_decide.
    - by intros [[_ [[= ->] ->]] _].
    - by intros [[He _] _].
  Qed.

  Lemma select_ready frozen w :
    ready w -> accepted frozen src w.
  Proof.
    intros [Hexact Hshape] x mid Halloc.
    apply allocated_at in Halloc as [-> ->]. by repeat split.
  Qed.

  Lemma first_read w :
    shape w -> next view w src 0 = Some (2%Z,first,common).
  Proof.
    intros (u & v & tail & Hrows). by rewrite /next /view /= Hrows.
  Qed.

  Lemma second_read w :
    shape w -> next view w src 2 = Some (3%Z,second,common).
  Proof.
    intros (u & v & tail & Hrows). by rewrite /next /view /= Hrows.
  Qed.

  Lemma after_clear w : rows (emptied src w) = [].
  Proof.
    rewrite /emptied. destruct (dictionaries (mapping w) !! src) as [[h xs]|] eqn:Hrow.
    - by rewrite /physical /= updated_cells.
    - by rewrite /physical /stored_cells Hrow.
  Qed.

  Lemma stored_after_write w x payload : rows (write w x payload) = rows w.
  Proof. rewrite /write. by destruct (sets w !! x) as [[h old]|]. Qed.

  Lemma first_preserves w : rows (initial w) = rows w.
  Proof. apply stored_after_write. Qed.

  Lemma final_empty w : rows (final w) = [].
  Proof.
    rewrite /DictCollision.final. destruct mode as [[|]|]; try apply after_clear.
    rewrite /staged /overwrite stored_after_write. apply after_clear.
  Qed.

  Lemma after_first w : shape w -> shape (initial w).
  Proof. by rewrite /shape first_preserves. Qed.

  Lemma end_of_walk w pos : rows w = [] -> next view w src pos = None.
  Proof.
    intros Hempty. rewrite /next /view /= Hempty /dict_next.
    destruct (pos <? 0)%Z; first done. by destruct (Z.to_nat pos).
  Qed.

  Lemma class_written frozen w payload :
    classified classes frozen w target -> classified classes frozen (write w target payload) target.
  Proof.
    intros (h & old & Hrow & Hclass). rewrite /write Hrow.
    exists h,payload. split; [apply updated_set|done].
  Qed.

  Lemma class_final frozen w :
    classified classes frozen w target -> classified classes frozen (final (initial w)) target.
  Proof.
    intros Hclass.
    have Hfirst : classified classes frozen (initial w) target by apply class_written.
    have Hcleared : classified classes frozen (emptied src (initial w)) target.
    { by rewrite /classified preserved. }
    rewrite /DictCollision.final. destruct mode as [[|]|]; try done. by apply class_written.
  Qed.

  Lemma final_registered w : registered w target -> registered (final w) target.
  Proof.
    intros Hreg. have Hempty : registered (emptied src w) target by rewrite /registered preserved.
    rewrite /DictCollision.final. destruct mode as [[|]|]; try done. by apply registered_write.
  Qed.

  Definition stage pos w :=
    registered w target /\
    ((pos = 0%Z /\ shape w /\ good w /\ here w = empty_table 0) \/
     (pos = 2%Z /\ shape w /\ good w /\ here w = single common first) \/
     rows w = []).

  Definition allowed w x k (h : hash) :=
    x = target /\ h = common /\ good w /\
    ((k = first /\ here w = empty_table 0) \/
     (k = second /\ here w = single common first)).

  Lemma stage_start x d w : assigned w x d ->
    x = target /\ d = src /\ stage 0 w.
  Proof.
    intros (before & [Haccept [frozen [prior Halloc]]] & [_ ->]).
    change (is_exact cls before d = true /\ input before d) in Haccept.
    destruct Haccept as [_ [-> Hshape]]. apply allocated_at in Halloc as [-> ->].
    have Hvalid := allocated_valid classes target prior frozen common.
    split; first done. split; first done. split; first exact (proj1 (proj2 Hvalid)).
    left. split; first done. split; first done. split; first done.
    by rewrite /table /SetFactory.allocate (known_current _ _ _ _ (updated_set _ _ _ _)).
  Qed.

  Lemma stage_next pos w j k h mid :
    stage pos w -> next view w src pos = Some (j,k,h) ->
    put target k h w (Returned tt) mid ->
    stage j mid /\ (length (rows mid) <= length (rows w))%nat.
  Proof.
    intros [Hreg [[-> [Hshape [Hvalid Htable]]]|[[-> [Hshape [Hvalid Htable]]]|Hempty]]] Hread Hput.
    - rewrite (first_read w Hshape) in Hread. injection Hread as <- <- <-.
      apply (vacant_insert src mode witness common w target first Hreg Htable)
        in Hput as [_ ->].
      have [Hvalid' Hsingle] := DictCollision.initialized common w target first Hvalid Htable.
      split; last by rewrite first_preserves. split; first exact (proj1 (proj2 Hvalid')).
      right. left. split; first done. split; first by apply after_first. done.
    - rewrite (second_read w Hshape) in Hread. injection Hread as <- <- <-.
      apply (collision_insert src mode witness common w target first second Hreg Htable (distinct p))
        in Hput as [_ ->].
      split; last by rewrite final_empty; apply Nat.le_0_l.
      split; first by apply final_registered. right. right. apply final_empty.
    - by rewrite (end_of_walk _ _ Hempty) in Hread.
  Qed.

  Lemma invariant a pos w :
    reached a pos w -> a = (target,src) /\ stage pos w.
  Proof.
    intros Hreach. induction Hreach as [w Hvalid|pos w j mid Hreach [-> Hstage] Hstep].
    - destruct a as [x d]. destruct (stage_start x d w Hvalid) as [-> [-> Hstage]]. done.
    - destruct (DictTransfer.advance _ _ _ _ _ _ _ Hstep) as (key & h & Hread & Hput).
      split; first done. exact (proj1 (stage_next pos w j key h mid Hstage Hread Hput)).
  Qed.

  Lemma safe x d pos w j k h :
    reached (x,d) pos w -> next view w d pos = Some (j,k,h) -> allowed w x k h.
  Proof.
    intros Hreach Hread. destruct (invariant _ _ _ Hreach)
      as [[= -> ->] [_ [[-> [Hshape [Hvalid Htable]]]|[[-> [Hshape [Hvalid Htable]]]|Hempty]]]].
    - rewrite (first_read w Hshape) in Hread. injection Hread as <- <- <-.
      split; first done. split; first done. split; [done|by left].
    - rewrite (second_read w Hshape) in Hread. injection Hread as <- <- <-.
      split; first done. split; first done. split; [done|by right].
    - by rewrite (end_of_walk _ _ Hempty) in Hread.
  Qed.

  Lemma bounded : nonexpanding view put assigned.
  Proof.
    intros a pos w j k h mid Hreach Hread Hput.
    destruct (invariant _ _ _ Hreach) as [-> Hstage].
    exact (proj2 (stage_next pos w j k h mid Hstage Hread Hput)).
  Qed.
End Factory.
