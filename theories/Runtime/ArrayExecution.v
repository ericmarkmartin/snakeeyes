From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  Length LengthHint Indexed Collections SequenceIterator ArrayDrain ArrayTrace
  ArrayWorker ArrayProgram ArrayResize ArrayEvaluation HintExample ArrayDrainExample
  ArrayClient ArrayEnd.
Import ListNotations.
Local Open Scope nat_scope.

(* The total evaluator runs both abstract workers on arbitrary finite
   inputs. The rank depends only on input occurrences, independently
   of the capacity estimate and of resizing. *)
Definition rank (_ : cursor obj) (w : world) := length (input w).

Definition list_run f n :=
  ArrayEvaluation.run (list_program f Target) Iterator tt rank
    (progress ListPayload f Target (λ _, Target) (λ _, tt) Iterator tt) n.
Definition tuple_run f n :=
  ArrayEvaluation.run (tuple_program f) Iterator tt rank
    (progress TuplePayload f Target target target Iterator tt) n.

Definition build_list f n : program world obj obj := λ w,
  match list_run f n w with
  | (Returned tt,last) => (Returned Target,last)
  | (Raised e,last) => (Raised e,close Target (Some e) last)
  end.

Definition evaluate f n k :=
  match k with
  | ListPayload => build_list f n
  | TuplePayload => tuple_run f n
  end.

Section Execution.
  Variable f : failure.
  Variable n : length_value maximum.
  Local Notation m := (ArrayClient.protocol f n).
  Variable x : obj.

  Lemma fill_ok : implements (fill m Target x) (list_run f n).
  Proof.
    intros w. apply (converted_list get dynamic (hint n) defaults ArrayClient.allocate
      (lists f) (tuples f) x Target w Iterator w n w _ (list_run f n w).2).
    - by intros.
    - apply estimate_at.
    - exact (run_ok (list_program f Target) Iterator tt rank
        (progress ListPayload f Target (λ _, Target) (λ _, tt) Iterator tt) n w).
    - by intros.
  Qed.

  Lemma list_ok : implements (as_list m x) (build_list f n).
  Proof.
    intros w. have Hfill := fill_ok w. rewrite /build_list.
    destruct (list_run f n w) as [[[]|e] last]; simpl in Hfill.
    - apply (SequenceIterator.list_success _ _ _ Target w); [by intros|exact Hfill].
    - apply (SequenceIterator.list_failure _ _ _ Target w e last);
        [by intros|exact Hfill|by intros].
  Qed.

  Lemma tuple_ok : implements (as_tuple m x) (tuple_run f n).
  Proof.
    intros w. apply (converted_tuple get dynamic (hint n) defaults ArrayClient.allocate
      (lists f) (tuples f) x w Iterator w n w _ (tuple_run f n w).2).
    - by intros.
    - apply estimate_at.
    - exact (run_ok (tuple_program f) Iterator tt rank
        (progress TuplePayload f Target target target Iterator tt) n w).
    - by intros.
  Qed.

  Lemma evaluate_ok k : implements (collect_iterator m k x) (evaluate f n k).
  Proof. destruct k; [apply list_ok|apply tuple_ok]. Qed.

  Lemma executed k w out after :
    collect_iterator m k x w out after <-> evaluate f n k w = (out,after).
  Proof.
    rewrite (evaluate_ok k w). destruct (evaluate f n k w) as [r last].
    split; [by intros [-> ->]|by intros [= <- <-]].
  Qed.
End Execution.

Example alias_execution :
  evaluate Available zero ListPayload (start sample) = (Returned Target,listed_result) /\
  evaluate Available zero TuplePayload (start sample) = (Returned Value,packed_result).
Proof. split; reflexivity. Qed.

Example failure_execution :
  evaluate (Refuse Trim) eight ListPayload (start [Item]) = (Raised Overflow,disposed) /\
  evaluate (Retire Grow) one TuplePayload (start pair_input) = (Raised Overflow,retired).
Proof. split; reflexivity. Qed.
