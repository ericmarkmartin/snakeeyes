From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Tracing Result TupleView GraphTuple.
From SnakeEyes.Palladium Require Import Language Sequences Items ProjectionRuns.

(* A direct published tuple projection uses the shared graph relation.
   Subclasses may have unrelated methods and extra strong references. *)
Section Tuple.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable w : sequence_state Id.
  Hypothesis Hvalid : consistent (storage w).
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published TuplePayload items).

  Lemma projected_tuple_contents :
    read_tuple (objects w) x = Some items.
  Proof.
    apply read_tuple_exact. exists (sequence_record header (Published TuplePayload items)).
    split; [exact (Hvalid _ _ _ Hrow)|apply published_tuple].
  Qed.

  Lemma tuple_projection_action i r after :
    item_action fault i x w r after <->
    array_read (tuple_arrays fault) items (objects w) i r (objects after) ∧ after = w.
  Proof.
    rewrite (item_exact _ _ _ _ _ _ _ _ _ Hrow) tuple_read_exact.
    split; [by intros [-> ->]|by intros [[-> _] ->]].
  Qed.

  (* Every permitted answer gives a safe interpreter run and an exact
     continuation on the collected graph. Conversely the complete
     program behavior requires this answer. *)
  Theorem tuple_projection_exact outside i r after :
    heap_closed (objects w) -> rooted (objects w) outside -> live (objects w) fault ->
    (array_read (tuple_arrays fault) items (objects w) i r after <->
      projection_behavior limit fault x items i w outside r ∧ after = objects w).
  Proof.
    intros Hclosed Houtside Hfault. rewrite tuple_read_exact. split.
    - intros [-> ->]. split; last done.
      exact (projected_runs limit fault x header TuplePayload items i w Hrow outside
        Hclosed Hvalid Houtside Hfault).
    - by intros [[-> _] ->].
  Qed.
End Tuple.
