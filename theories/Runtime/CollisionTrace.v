From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Objects Number
  Calls Comparison ComparisonTrace Mutation IdentityTable ProbeOrder HashProbe TableLookup
  SequenceStorage DictWalk DictStorage SetInsertion SetAdd SetRemoval SetStorage SetPrefix
  LinearSet LinearSearch LinearAdd.
From SnakeEyes.Runtime Require Import Collections SetFactory PopulateSet DictTransfer
  DictInsertion GraphTransfer DictCollision.
From SnakeEyes.Runtime Require Import CollisionFactory.
From SnakeEyes.Runtime Require Import SetCount.

Section Trace.
  Context `{Countable Id} {maximum : Z}.
  Variable p : collision_profile Id.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Local Notation state := (set_world Id).
  Local Notation classes := (set_types p).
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

  Local Notation view := (GraphTransfer.view (stored common)).
  Local Notation copy := (DictTransfer.transfer view put target src).
  Local Notation operation := (CollisionFactory.plan p common mode base).
  Local Notation fallback := (CollisionFactory.graph p base).
  Local Notation factory := (CollisionFactory.model p common mode base).
  Local Notation endstate w := (final (initial w)).
  Local Notation accept := (DictCollision.accept mode second).
  Local Notation new frozen := (set_call factory frozen (Some src)).
  Local Notation free := (SetFactory.prepared classes target).

  Definition result w frozen := endstate (allocated w frozen).
  Definition returned : api_result Id Id :=
    match mode with Some _ => Returned target | None => Raised second end.

  Lemma empty_lookup w frozen : here (allocated w frozen) = empty_table 0.
  Proof. by rewrite /table /SetFactory.allocate (known_current _ _ _ _ (updated_set _ _ _ _)). Qed.

  Lemma copy_at w :
    shape p w -> good w -> here w = empty_table 0 ->
    effect_at copy w accept (endstate w).
  Proof.
    intros Hshape Hvalid Hempty out after.
    have [Hgood Htable] := DictCollision.initialized common w target first Hvalid Hempty.
    have Hfirst := vacant_insert src mode witness common w target first (proj1 (proj2 Hvalid)) Hempty.
    have Hsecond := collision_insert src mode witness common (initial w) target first second
      (proj1 (proj2 Hgood)) Htable (distinct p).
    have Ha := first_read p common _ Hshape.
    have Hb := second_read p common _ (after_first p common _ Hshape).
    have Hc := end_of_walk p common _ 3 (final_empty p common mode (initial w)).
    rewrite /copy /transfer (DictTransfer.insert_at _ _ _ _ _ _ _ _ _ _ Ha Hfirst).
    destruct mode as [b|].
    - rewrite (DictTransfer.insert_at _ _ _ _ _ _ _ _ _ _ Hb Hsecond).
      exact (stop_at _ _ _ _ _ _ Hc out after).
    - exact (DictTransfer.failure_at _ _ _ _ _ _ _ _ _ _ _ Hb Hsecond out after).
  Qed.

  Lemma filled_at frozen w x mid :
    alloc p base frozen w (Returned x) mid ->
    input p mid src ->
    x = target /\ effect_at (DictInsertion.fill operation x src) mid accept (result w frozen).
  Proof.
    intros Halloc [_ Hshape]. apply allocated_at in Halloc as [-> ->]. split; first done.
    apply (chain_success_at (succeed tt) (λ _, copy) tt (allocated w frozen) (allocated w frozen)).
    - by intros.
    - exact (copy_at (allocated w frozen) Hshape (allocated_valid _ _ _ _ _) (empty_lookup _ _)).
  Qed.

  Lemma classified_after frozen w :
    classified classes frozen (result w frozen) target.
  Proof. apply (class_final p). apply allocated_class. Qed.

  Lemma seal_at frozen w last :
    sealed (population operation) fallback frozen target (result w frozen) last <->
      last = result w frozen.
  Proof.
    split; first by intros [-> _].
    intros ->. split; first done.
    eexists. exact (classified_elements _ _ _ _ (classified_after frozen w)).
  Qed.

  Lemma construct_at frozen w :
    free w -> ready p w ->
    effect_at (new frozen) w returned (result w frozen).
  Proof.
    intros Hfree [Hcls Hshape].
    have Halloc := create_at classes target exc fallback w frozen Hfree.
    have Hdict : exact_dict fallback (allocated w frozen) src = true /\
      input p (allocated w frozen) src by repeat split.
    have Hcopy := copy_at (allocated w frozen) Hshape
      (allocated_valid _ _ _ _ _) (empty_lookup _ _).
    have Hseal := seal_at frozen w. rewrite /result in Hseal *. rewrite /returned /factory /model.
    destruct mode as [b|].
    - exact (completed (plan p common (Some b) base) fallback frozen src w target
        (allocated w frozen) (allocated w frozen) _ _ Halloc Hdict ltac:(by intros) Hcopy Hseal).
    - exact (insertion_failed (plan p common None base) fallback frozen src w target
        (allocated w frozen) (allocated w frozen) second _
        (DictCollision.final src None common (initial (allocated w frozen)) target second)
        Halloc Hdict ltac:(by intros) Hcopy ltac:(done)).
  Qed.

  Lemma installed frozen w : registered (result w frozen) target.
  Proof.
    destruct (classified_after frozen w) as (h & payload & Hrow & _). by exists (h,payload).
  Qed.

  Lemma contents_after frozen w :
    rows (result w frozen) = [] /\
    members (here (result w frozen)) = residents mode first second.
  Proof.
    split; first apply final_empty.
    have [Hgood Htable] := DictCollision.initialized common (allocated w frozen) target first
      (allocated_valid _ _ _ _ _) (empty_lookup _ _).
    exact (final_members _ _ _ _ _ _ _ (proj1 (proj2 Hgood)) Htable).
  Qed.

  Lemma stored_after frozen w :
    stored_keys (result w frozen) target = Some (residents mode first second).
  Proof.
    rewrite (stored_members _ _ (installed frozen w)). by rewrite (proj2 (contents_after frozen w)).
  Qed.
End Trace.
