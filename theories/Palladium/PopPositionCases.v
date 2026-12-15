From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences ListPop PopPosition
  PopObserved CaseAnalysis CaseTyping PopCases.

Section Hit.
  Context `{Countable Id}.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable pre post contents : list Id.
  Local Notation items := (pre ++ y :: post).
  Local Notation remaining := (pre ++ post).

  (* The receiver's permission is also the returned object's permission
     in the alias case. Only the distinct case needs a second list. *)
  Definition selected_row :=
    if decide (x = y) then (header,remaining) else (target,contents).

  Definition changed_world (w : sequence_world Id) :=
    put_payload w x header (Published ListPayload remaining).

  Lemma selected_payload w :
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    payloads (changed_world w) !! y =
      Some (selected_row.1, Published ListPayload selected_row.2).
  Proof.
    intros Hother. rewrite /changed_world /put_payload /selected_row /=.
    destruct (decide (x = y)) as [->|Hne].
    - by rewrite lookup_insert_eq.
    - rewrite lookup_insert_ne; last done. by apply Hother.
  Qed.

  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id length_slot.
  Local Notation selected := (row_length limit fault methods selected_row.1 selected_row.2).

  Lemma selected_length :
    delivered_length limit fault x y header target contents methods remaining = selected.
  Proof. rewrite /selected_row /delivered_length. by case_decide. Qed.

  Theorem position_report fail n :
    pop_index (length items) n = Z.of_nat (length pre) ->
    pop_report x y limit fault header target contents methods fail items n =
      Some ((selected,remaining) :: if fail then [(Raised fault,items)] else []).
  Proof.
    intros Hindex. rewrite /pop_report /pop_cases Hindex position_index remove_position.
    rewrite /chain_cases /apply_case /select_measurement /selected_row.
    destruct (decide (x = y)) as [->|Hne].
    - rewrite decide_True; last done.
      destruct fail; rewrite /= /project_case /case_result /predicted_length /source_of
        decide_True; done.
    - rewrite decide_False; last done. rewrite decide_True; last done.
      destruct fail; rewrite /= /project_case /case_result /predicted_length /source_of
        decide_False; done.
  Qed.

  Corollary position_stored n :
    pop_index (length items) n = Z.of_nat (length pre) ->
    methods !! sequence_class selected_row.1 = Some StoredLength ->
    (Z.of_nat (length selected_row.2) ≤ limit)%Z ->
    pop_report x y limit fault header target contents methods false items n =
      Some [(Returned (Z.of_nat (length selected_row.2)),remaining)].
  Proof.
    intros Hindex Hmethod Hbound.
    by rewrite (position_report false _ Hindex) /row_length Hmethod checked_value.
  Qed.
End Hit.
