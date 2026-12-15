From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length ContainerSize TemporarySize
  Collections SetStorage SetFactory SetCount FactoryCount.

Section Measure.
  Context `{Countable Id}.
  Variable classes : set_classes Id.
  Variable target memory_error : Id.
  Local Notation state := (set_world Id).
  Variable base : collection_model state Id Id.
  Variable maximum : Z.
  Variable release : Id -> option Id -> state -> state -> Prop.
  Local Notation model := (factory classes target memory_error base).
  Local Notation source frozen := (set_call model frozen None).
  Local Notation view := (sizes maximum (Id := Id)).
  Local Notation measure frozen := (temporary_size view SetEntries release (source frozen)).
  Implicit Types (w after : state) (frozen : bool).

  (* Read the cardinality before release. The final state is determined
     by the release relation, even when the temporary has a finalizer. *)
  Lemma measure_fresh w frozen after :
    (0 <= maximum)%Z -> prepared classes target w ->
    (forall last, release target None (allocate classes target w frozen) last <-> last = after) ->
    sized view SetEntries (source frozen) w /\
    exists n, length_Z n = 0%Z /\ effect_at (measure frozen) w (Returned n) after.
  Proof.
    intros Hmax Hready Hdrop.
    destruct (allocated_count classes target maximum w frozen Hmax) as (n & Hcount & Hn).
    have [Hview Hrun] := measured_at view SetEntries release (source frozen) w target _ n after
      (create_at _ _ _ _ _ _ Hready) Hcount Hdrop.
    split; first done. by exists n.
  Qed.

  Lemma measure_exhausted w frozen :
    ~fresh target w ->
    sized view SetEntries (source frozen) w /\
    effect_at (measure frozen) w (Raised memory_error) w.
  Proof.
    intros Hused. apply construction_error. by apply exhausted_at.
  Qed.
End Measure.
