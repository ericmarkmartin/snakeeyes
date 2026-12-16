From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Length Analysis
  ReturnObject ReturnSafety ReturnExamples Decision DecisionObserve DecisionObject TruthSequence
  TruthSafety TruthExamples TruthMutation Select SelectReport SelectChecks SelectSafety.

Definition selection_start h xs :=
  alias_start h 3 receiver_header ListPayload xs {[2 := StoredLength]}.
Definition stored_facts n := Facts n (Some StoredLength).
Definition choose_test method := question 100%Z 5 (bool_class method).

Definition selection_safe h xs y how method P :=
  adequate (Λ := decision_machine (return_model example_model) (result_query (choose_test method)))
    NotStuck (enter [y;3] [] (short_circuit how tt)) ((selection_start h xs,None),None)
    (object_exit objects P).

Lemma check_choice h xs y how method count r P :
  heap_closed h -> live h 5 -> live h y ->
  object_at h 3 (sequence_record receiver_header (Published ListPayload xs)) ->
  predicts_count xs count ->
  infer_selection TrackUpdates 100%Z ListPayload method how 3 y (stored_facts count) = Some r ->
  (∀ w out, selection_result 5 3 receiver_header ListPayload r w out ->
    ∀ v, choose_test method tt 3 (selection_start h xs) v w ->
    out = operand_result how 3 y v -> P w out) ->
  selection_safe h xs y how method P.
Proof.
  intros Hheap Hfault Hy Hobj Hcount Hinfer Hpost. eapply decision_observation.
  - apply (inferred_selection_safe 5 h 3 y receiver_header ListPayload xs
      {[2 := StoredLength]} return_exampleΣ TrackUpdates 100%Z (bool_class method)
      how (stored_facts count) r); try done.
    by destruct method.
  - intros k status σ Hsteps (out & Hdecode & Hpending & Hclosed & Hlive &
      Hsummary & v & Htest & Hout). exists out.
    split; first done. split; first done. split; first done. split; first done.
    by eapply Hpost.
Qed.

(* When x and y differ and x or y returns y, the original list is
   empty. No input size is required. This does not claim that y is
   empty, or even a list. *)
Definition unknown_choice y := Selection [(3,stored_facts None);(y,stored_facts (Some 0))] true.

Theorem learns_empty_receiver h xs :
  heap_closed h -> live h 5 -> live h 4 ->
  object_at h 3 (sequence_record receiver_header (Published ListPayload xs)) ->
  selection_safe h xs 4 OrElse None (λ after out, out = Returned 4 ->
    payloads (storage after) !! 3 = Some (receiver_header,Published ListPayload [])).
Proof.
  intros Hheap Hfault Hy Hobj. apply (check_choice h xs 4 OrElse None None (unknown_choice 4));
    try done.
  intros w out Hsummary v Htest Hout Heq. subst out. rewrite Heq in Hsummary.
  destruct (inferred_count 5 3 receiver_header ListPayload (unknown_choice 4) w 4 0
    eq_refl Hsummary) as (items & Hrow & Hlen). by apply nil_length_inv in Hlen; subst items.
Qed.

Example alias_blocks_empty_inference :
  infer_selection TrackUpdates 100%Z ListPayload None OrElse 3 3 (stored_facts None) =
    Some (unknown_choice 3) ∧ count_on_return (unknown_choice 3) 3 0 = false.
Proof. done. Qed.

Example nonempty_alias_returns_self :
  selected_run example_model (choose_test None) [3;3] (short_circuit OrElse tt)
    (initial_state ListPayload) 3 (Returned 3) (initial_state ListPayload).
Proof.
  apply short_circuit_exact. exists (Returned true). split; last done.
  by apply fallback_selected.
Qed.

Definition clear_on_test := Some (BooleanMethod ClearList (Some false)).
Definition cleared_choice (y : nat) := Selection [(y,stored_facts (Some 0))] false.

(* The fallback is the repeated item. Its last two list edges have
   disappeared by the time the selected identity leaves the frame. *)
Example choose_removed_item :
  selection_safe (starting_heap ListPayload) receiver_items 4 OrElse clear_on_test
    (λ after out, out = Returned 4 ∧
      payloads (storage after) !! 3 = Some (receiver_header,Published ListPayload [])).
Proof.
  apply (check_choice _ _ _ _ _ None (cleared_choice 4));
    [apply check_closed_exact|apply check_live_exact|apply check_live_exact| | | |]; try done.
  intros w out Hsummary v Htest Hout.
  have Hresult := inferred_identity 5 3 receiver_header ListPayload (cleared_choice 4)
    w 4 out eq_refl Hsummary. rewrite Hresult in Hsummary |- *. split; first done.
  destruct (inferred_count 5 3 receiver_header ListPayload (cleared_choice 4) w 4 0
    eq_refl Hsummary) as (items & Hrow & Hlen). by apply nil_length_inv in Hlen; subst items.
Qed.

Example select_after_error how :
  selection_safe (starting_heap ListPayload) receiver_items 4 how
    (Some (BooleanMethod AppendSelf None)) (λ after out, out = Raised 5 ∧ after = failure_final).
Proof.
  apply (check_choice _ _ _ _ _ None (Selection [] true));
    [apply check_closed_exact|apply check_live_exact|apply check_live_exact| | | |]; try done.
  intros w out Hsummary v Htest ->.
  apply (append_boolean 100%Z 5 (bool_class (Some (BooleanMethod AppendSelf None)))
    3 failure_start receiver_header receiver_items None _ _ eq_refl eq_refl)
    in Htest as [-> ->]. done.
Qed.
