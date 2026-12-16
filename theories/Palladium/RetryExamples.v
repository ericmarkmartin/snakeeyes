From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples PopBootstrap PopCallerExamples
  PopPositionCases PopPositionSafety PopObserved RetryTrace RetryBehavior.

(* Lists 3 and 7 share one class. In [y,4], the first element can
   name either the receiver or the independent empty list. *)
Definition retry_heap y : object_heap nat :=
  <[3 := Some (sequence_record nested_header (Published ListPayload [y;4]))]>
    (<[7 := Some (sequence_record nested_header (Published ListPayload []))]>
      (starting_heap ListPayload)).

Definition retry_world y :=
  storage (nested_start (retry_heap y) ∅ 3 y nested_header nested_header [y;4] []).
Definition retry_methods : gmap nat length_slot := {[1 := StoredLength]}.
Definition rejecting_methods : gmap nat length_slot := {[1 := RaisingLength]}.
Definition retry_value (y : nat) := if decide (3 = y) then 1%Z else 0%Z.

Section Trial.
  Variable y : nat.
  Variable limit : Z.
  Hypothesis Hy : y = 3 ∨ y = 7.
  Hypothesis Hlimit : (1 ≤ limit)%Z.
  Local Notation initial := (retry_world y).
  Local Notation changed := (changed_world 3 nested_header [] [4] initial).
  Local Notation chosen := (selected_row 3 y nested_header nested_header [] [4] []).
  Local Notation behavior table :=
    (retry_behavior 3 y nested_header nested_header [] [4] [] limit 5 table initial (-2)%Z true).
  Local Notation run table := (retry_measurement limit 5 true 3 (SequenceState initial table) (-2)%Z).
  Local Notation normal := (Returned (retry_value y)).

  Lemma trial_closed :
    heap_closed (sequence_heap initial) ∧ consistent initial ∧ live (sequence_heap initial) 5.
  Proof.
    split; first by apply check_closed_exact; destruct Hy as [-> | ->].
    split.
    - apply nested_consistent; first by rewrite /object_at /retry_heap lookup_insert_eq.
      intros Hne. destruct Hy as [-> | ->]; first done.
      by rewrite /object_at /retry_heap lookup_insert_ne // lookup_insert_eq.
    - by apply check_live_exact; destruct Hy as [-> | ->].
  Qed.

  Theorem checked_trial : behavior retry_methods normal.
  Proof.
    destruct trial_closed as (Hclosed & Hconsistent & Hlive).
    have Hanswer : retry_value y = Z.of_nat (length chosen.2) by destruct Hy as [-> | ->].
    rewrite Hanswer. apply retry_stored; try done.
    - apply outer_start.
    - apply nested_other.
    - by destruct Hy as [-> | ->].
    - rewrite -Hanswer /retry_value. case_decide; lia.
  Qed.

  Theorem trial_traces :
    run retry_methods 6 normal (SequenceState changed retry_methods) ∧
    run retry_methods 9 normal (SequenceState changed retry_methods) ∧
    run retry_methods 6 (Raised 5) (SequenceState initial retry_methods).
  Proof.
    destruct checked_trial as (_ & _ & Hexact).
    split; [|split]; apply Hexact.
    - left. split; first by left. done.
    - left. split; first by right. done.
    - by right.
  Qed.

  (* Failure of the selected method after a first-attempt commit and
     two failed deletions both cost six steps and raise the same
     reserved fault. Only the committed execution removes the cell. *)
  Lemma failing_trial table :
    row_length limit 5 table chosen.1 chosen.2 = Raised 5 ->
    run table 6 (Raised 5) (SequenceState changed table) ∧
    run table 9 (Raised 5) (SequenceState changed table) ∧
    run table 6 (Raised 5) (SequenceState initial table) ∧ changed ≠ initial.
  Proof.
    intros Herror. destruct trial_closed as (Hclosed & Hconsistent & Hlive).
    have Hcheck : behavior table (Raised 5).
    { rewrite -Herror. apply checked_retry; [done|done|apply outer_start|apply nested_other|done|done]. }
    destruct Hcheck as (_ & _ & Hexact). split.
    - apply Hexact. left. split; first by left. done.
    - split; first by apply Hexact; left; split; first right.
      split; first by apply Hexact; right.
      have Hshort : payloads changed !! 3 = Some (nested_header, Published ListPayload [4])
        by rewrite /changed_world /put_payload /= lookup_insert_eq.
      have Hlong : payloads initial !! 3 = Some (nested_header, Published ListPayload [y;4])
        by apply outer_start.
      by intros Heq; rewrite Heq Hlong in Hshort.
  Qed.

  Theorem same_cost_and_error :
    run ∅ 6 (Raised 5) (SequenceState changed ∅) ∧
    run ∅ 6 (Raised 5) (SequenceState initial ∅) ∧ changed ≠ initial.
  Proof.
    have Herror : row_length limit 5 ∅ chosen.1 chosen.2 = Raised 5
      by rewrite /row_length lookup_empty.
    destruct (failing_trial ∅ Herror) as (Hone & _ & Htwo & Hneq). done.
  Qed.

  Theorem rejecting_trial :
    run rejecting_methods 6 (Raised 5) (SequenceState changed rejecting_methods) ∧
    run rejecting_methods 9 (Raised 5) (SequenceState changed rejecting_methods) ∧
    run rejecting_methods 6 (Raised 5) (SequenceState initial rejecting_methods) ∧
    changed ≠ initial.
  Proof. apply failing_trial. by destruct Hy as [-> | ->]. Qed.
End Trial.
