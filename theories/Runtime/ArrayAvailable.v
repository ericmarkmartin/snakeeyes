From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import ArrayExecution ArrayOrder.

(* This is a partial correctness property. Separately, the evaluator
   supplies an actual outcome, so ruling out exceptions entails success. *)
Definition never_raises {W A E} (action : effect W A E) :=
  forall w e after, ~ action w (Raised e) after.

Lemma build_no_error {W O M N C A E} (m : array_worker W O M N C A E) it token n :
  never_raises (seed m n) -> never_raises (ArrayDrain.read m it token) ->
  (forall c x, never_raises (store m c x)) ->
  (forall c, never_raises (ArrayDrain.finish m c)) ->
  never_raises (ArrayDrain.build m it token n).
Proof.
  intros Hseed Hread Hstore Hfinish w e after Hrun.
  apply chain_raised in Hrun as [H|(c & mid & _ & Hloop)].
  - exact (Hseed _ _ _ H).
  - apply ArrayTrace.failure in Hloop as (xs & d & last & _ & Hfail).
    destruct Hfail as [(first & Hr & _)|[(x & first & _ & Hs)|(first & _ & Hf)]].
    + exact (Hread _ _ _ Hr).
    + exact (Hstore _ _ _ _ _ Hs).
    + exact (Hfinish _ _ _ _ Hf).
Qed.

Section Available.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Local Notation service := (allocator kind Available dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read Available)).
  Local Notation m := (ArrayProgram.model p).

  Lemma ready stage c item w :
    exists d after, prepare kind service stage c item w = (Returned d,after).
  Proof.
    rewrite /prepare. destruct (request kind stage c); by eexists _,_.
  Qed.

  Lemma built it token n :
    never_raises (ArrayDrain.build m it token n).
  Proof.
    apply build_no_error.
    - by intros w e after [H _].
    - intros w e after H. apply (read_result p) in H.
      change (read Available it token w = (Raised e,after)) in H.
      rewrite /read in H. by destruct (input w).
    - intros c x w e after H. apply (stored_result p) in H.
      change (append kind service c x w = (Raised e,after)) in H.
      destruct (ready Grow c (Some x) w) as (d & next & Hready).
      by rewrite /append /bind Hready in H.
    - intros c w e after H. apply (finished_result p) in H.
      change (ArrayResize.finish kind service c w = (Raised e,after)) in H.
      destruct (ready Trim c None w) as (d & next & Hready).
      by rewrite /ArrayResize.finish /bind Hready in H.
  Qed.
End Available.

Lemma returns n k w : exists y, (evaluate Available n k w).1 = Returned y.
Proof.
  destruct k.
  - exists Target. rewrite /evaluate /build_list.
    have Hrun := run_ok (list_program Available Target) Iterator tt rank
      (progress ListPayload Available Target (λ _, Target) (λ _, tt) Iterator tt) n w.
    change (effect_at (ArrayDrain.build (lists Available Target) Iterator tt n) w
      (list_run Available n w).1 (list_run Available n w).2) in Hrun.
    destruct (list_run Available n w) as [[[]|e] after]; first done.
    exfalso. apply (built ListPayload Target (λ _, Target) (λ _, tt) Iterator tt n w e after).
    by apply Hrun.
  - rewrite /evaluate. have Hrun := run_ok (tuple_program Available) Iterator tt rank
      (progress TuplePayload Available Target target target Iterator tt) n w.
    change (effect_at (ArrayDrain.build (tuples Available) Iterator tt n) w
      (tuple_run Available n w).1 (tuple_run Available n w).2) in Hrun.
    destruct (tuple_run Available n w) as [[y|e] after]; first by exists y.
    exfalso. apply (built TuplePayload Target target target Iterator tt n w e after).
    by apply Hrun.
Qed.

Lemma output_when f n k w (base : collection_model world obj obj) :
  (exists y, (evaluate f n k w).1 = Returned y) ->
  exists y after,
    evaluate f n k w = (Returned y,after) /\
    Indexed.contents (arrays (observer base)) k after y = Some (input w) /\
    input after = [] /\ kept after = input w ++ retained w.
Proof.
  intros [y Hrun].
  have Hcall := evaluate_ok f n Source k w.
  destruct (evaluate f n k w) as [out after]. simpl in Hrun. subst out.
  exists y,after. split; first done.
  have Hrun : collect_iterator (ArrayClient.protocol f n) k Source w (Returned y) after
    by apply Hcall.
  split; first exact (ArrayOrder.visible _ _ _ _ _ _ _ _ Hrun).
  have [Hout [Hempty Hret]] := ordered _ _ _ _ _ _ _ Hrun.
  split; first done. by rewrite /kept Hout Hret.
Qed.

Lemma exact_output n k w (base : collection_model world obj obj) :
  exists y after,
    evaluate Available n k w = (Returned y,after) /\
    Indexed.contents (arrays (observer base)) k after y = Some (input w) /\
    input after = [] /\ kept after = input w ++ retained w.
Proof. apply output_when. apply returns. Qed.
