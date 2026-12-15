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
From SnakeEyes.Runtime Require Import Length ContainerSize TemporarySize CollisionTrace.

(* The failing comparison short-circuits the client's measurement. *)
Definition answer (mode : option bool) : Z :=
  match mode with Some true => 1 | Some false => 2 | None => -1 end.

Section Measurement.
  Context `{Countable Id} {maximum : Z}.
  Variable p : collision_profile Id.
  Variable common : hash_value maximum.
  Variable mode : option bool.
  Variable base : collection_model (set_world Id) Id Id.
  Local Notation state := (set_world Id).
  Local Notation src := (origin p).
  Local Notation target := (destination p).
  Local Notation classes := (set_types p).
  Local Notation exc := (memory_error p).
  Local Notation graph := (CollisionFactory.graph p base).
  Local Notation model := (CollisionFactory.model p common mode base).
  Local Notation last_world w frozen := (result p common mode w frozen).
  Local Notation new frozen := (set_call model frozen (Some src)).
  Implicit Types (w after : state) (frozen : bool).

  Lemma occupied w frozen :
    ~fresh target w -> effect_at (new frozen) w (Raised exc) w.
  Proof.
    intros Hused.
    exact (alloc_error_at (population (plan p common mode base)) graph frozen src w exc w
      (exhausted_at classes target exc graph w frozen Hused)).
  Qed.

  Variable limit : Z.
  Local Notation view := (sizes limit (Id := Id)).
  Variable release : Id -> option Id -> state -> state -> Prop.

  Lemma measure_at w frozen after :
    (2 <= limit)%Z -> SetFactory.prepared classes target w -> ready p w ->
    (match mode with
     | Some _ => forall last, release target None (last_world w frozen) last <-> last = after
     | None => after = last_world w frozen
     end) ->
    sized view SetEntries (new frozen) w /\
    exists out, (encode_result length_Z (-1)%Z out).1 = answer mode /\
      pending out = pending (returned p mode) /\
      effect_at (temporary_size view SetEntries release (new frozen)) w out after.
  Proof.
    intros Hlimit Hgiven Hready Hrelease.
    have Hcall := construct_at p common mode base frozen w Hgiven Hready.
    have Hreg := installed p common mode frozen w.
    have Hmembers := proj2 (contents_after p common mode frozen w).
    destruct mode as [b|].
    - have Hsize : cardinal (result p common (Some b) w frozen) target = answer (Some b).
      { rewrite /cardinal Hmembers. by destruct b. }
      destruct (count_complete limit _ _ Hreg ltac:(rewrite Hsize; destruct b; simpl; lia))
        as (n & Hcount & Hn).
      destruct (measured_at view SetEntries release _ w target _ n after Hcall Hcount Hrelease)
        as [Hvalid Hexact].
      split; first done. exists (Returned n). split; [by rewrite -Hsize -Hn|done].
    - subst after.
      destruct (construction_error view SetEntries release _ _ _ _ Hcall) as [Hvalid Hexact].
      split; first done. by exists (Raised (candidate p)).
  Qed.
End Measurement.
