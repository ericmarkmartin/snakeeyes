From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Palladium Require Import Language Sequences ListPop RelativeIndex
  PopObserved PopPosition PopPositionCases PopPositionSafety RetryPop RetryTrace.

Section Behavior.
  Context `{Countable Id}.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable pre post contents : list Id.
  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id length_slot.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation chosen := (selected_row x y header target pre post contents).
  Local Notation items := (pre ++ y :: post).
  Local Notation start := (SequenceState w methods).

  Definition retry_behavior (fail : bool) :=
    method_behavior x y header target pre post contents limit fault methods w n fail
      (retry_pop n) (λ k, k = 6 ∨ (fail = true ∧ k = 9)) 6.

  (* A second attempt contributes a successful path with a different
     cost. Both successes have the same final row and measure the same
     object. The executable row report is reused without modification. *)
  Theorem checked_retry fail :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    retry_behavior fail (row_length limit fault methods chosen.1 chosen.2).
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex.
    have Hhit : at_index items (pop_index (length items) n) = Some y by rewrite Hindex position_index.
    apply checked_method; try done.
    - intros γ η δ.
      exact (retry_pop_typed limit fault fail x y header items n Hhit positionΣ None γ η δ).
    - intros k out after.
      have Htrace := retry_measurement_exact limit fault fail x y start header items n
        Hx Hhit k out after.
      rewrite /retry_measured_exit Hindex remove_position in Htrace. exact Htrace.
  Qed.

  Corollary retry_stored fail :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    methods !! sequence_class chosen.1 = Some StoredLength ->
    (Z.of_nat (length chosen.2) ≤ limit)%Z ->
    retry_behavior fail (Returned (Z.of_nat (length chosen.2))).
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex Hmethod Hbound.
    have Hchecked := checked_retry fail Hclosed Hconsistent Hx Hy Hfault Hindex.
    by rewrite /row_length Hmethod checked_value in Hchecked.
  Qed.
End Behavior.
