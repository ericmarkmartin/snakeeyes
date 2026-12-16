From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples PairExamples
  ReturnObject TruthSequence TruthExamples Select FrameLink FixedFrame ProjectionCaller
  MeasureCaller MeasureSweep MeasureExamples.

(* Exhibit both executions. Selection runs under the initial class
   table, while the caller starts only after collection. *)
Local Notation w := (two_operands true).
Local Notation changed k := (install_slot w 3 k).
Local Notation swept k r := (projection_boundary ∅ 5 (changed k) r).
Local Notation question_for k b := (question 100%Z 5
  (bool_class (Some (BooleanMethod (Install k) b)))).

Definition installed_selection k b steps r :=
  selected_run example_model (question_for k b) [7;3] (short_circuit OrElse tt)
    w steps r (changed k).
Definition measured_after_install k r steps final :=
  let state := swept k r in
  fixed_frame example_model (start_caller r measure_output) (state,pending_error r)
    steps final (state,pending_error final).

Lemma false_after_install k : installed_selection k (Some false) 3 (Returned 7).
Proof.
  apply short_circuit_exact. exists (Returned false). split; last done.
  apply (boolean_selected 100%Z 5 (bool_class (Some (BooleanMethod (Install k) (Some false))))
    3 w (BooleanMethod (Install k) (Some false)) _ _ eq_refl).
  by exists (Returned tt).
Qed.

Lemma returned_row_after_install k :
  let state := swept k (Returned 7) in
  objects state !! 3 = Some None ∧ payloads (storage state) !! 3 = None ∧
  payloads (storage state) !! 7 = Some ((pair_headers true).2,Published ListPayload [4]) ∧
  live (objects state) 7.
Proof.
  intros state. split; first done. split; first done. split; first done.
  by apply check_live_exact.
Qed.

Example retired_receiver_changes_length :
  let k := Override 7 in
  installed_selection k (Some false) 3 (Returned 7) ∧
  measured_after_install k (Returned 7) 1 (Returned 7%Z).
Proof.
  intros k. split; first apply false_after_install.
  destruct (returned_row_after_install k) as (_ & _ & _ & Hlive).
  exact (swept_measure_trace ∅ 100%Z 5 (changed k) (Returned 7) Hlive).
Qed.

Example selected_then_raised :
  installed_selection RaisingLength (Some false) 3 (Returned 7) ∧
  measured_after_install RaisingLength (Returned 7) 1 (Raised 5).
Proof.
  split; first apply false_after_install.
  destruct (returned_row_after_install RaisingLength) as (_ & _ & _ & Hlive).
  exact (swept_measure_trace ∅ 100%Z 5 (changed RaisingLength) (Returned 7) Hlive).
Qed.

Example raised_before_selection :
  installed_selection StoredLength None 1 (Raised 5) ∧
  objects (swept StoredLength (Raised 5)) !! 3 = Some None ∧
  objects (swept StoredLength (Raised 5)) !! 7 = Some None ∧
  measured_after_install StoredLength (Raised 5) 0 (Raised 5).
Proof.
  split.
  - apply short_circuit_exact. exists (Raised 5). split; last done.
    apply (boolean_selected 100%Z 5 (bool_class (Some (BooleanMethod (Install StoredLength) None)))
      3 w (BooleanMethod (Install StoredLength) None) _ _ eq_refl).
    by exists (Returned tt).
  - split; first done. split; first done. apply fixed_final.
Qed.
