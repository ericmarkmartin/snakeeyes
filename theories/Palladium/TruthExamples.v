From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage CheckGraph Result Truth.
From SnakeEyes.Palladium Require Import Language Sequences Examples Length Safety Analysis
  Decision DecisionScope DecisionTrace TruthTest TruthSequence TruthPredict TruthType TruthSafety TruthRun.

(* Two local names denote object 3. One name triggers a test. Both
   continuations use the other name to see the post-call payload. *)
Definition measure_on_false : decision unit hook :=
  if_truth 0 (ThenRun (ReturnConstant 0)) (ThenRun (ReturnLength 1)).
Definition probe_after_test : decision unit hook :=
  if_truth 0 (ThenRun (ReturnLength 1)) (ThenRun (ReturnLength 1)).
Definition bool_class (method : option boolean_method) : gmap nat boolean_method :=
  match method with Some m => {[2 := m]} | None => ∅ end.
Definition truth_start family k :=
  alias_start (starting_heap family) 3 receiver_header family receiver_items {[2 := k]}.
Definition truth_case family k method tree expected :=
  adequate (Λ := decision_machine example_model (question 100%Z 5 (bool_class method)))
    NotStuck (enter [3;3] [] tree) (truth_start family k,None)
    (λ out σ, out = expected ∧ exit_valid objects out σ).

Lemma derive_truth family k method tree expected r :
  check_truth TrackUpdates 100 family method 1 [] tree (Facts (Some 2) (Some k)) = Some r ->
  (∀ out, admits 5 r out -> out = expected) -> truth_case family k method tree expected.
Proof.
  intros Hcheck Hresult.
  apply (truth_safe TrackUpdates 100 5 (bool_class method) (starting_heap family) 3
    receiver_header family receiver_items {[2 := k]} 1 (Facts (Some 2) (Some k))
    [] [] tree r (λ out, out = expected)); [ | | |done|done| | |done].
  - apply check_closed_exact. destruct family; vm_compute; reflexivity.
  - by destruct family.
  - apply check_live_exact. by destruct family.
  - by constructor.
  - by destruct method.
Qed.

Lemma derive_truth_value family k method tree z :
  check_truth TrackUpdates 100 family method 1 [] tree (Facts (Some 2) (Some k)) =
    Some (single_value z) ->
  truth_case family k method tree (Returned z).
Proof.
  intros Hcheck. eapply derive_truth; first exact Hcheck.
  intros out Hout. eapply proves_value_sound; last exact Hout.
  by rewrite /proves_value /= !Z.eqb_refl.
Qed.

Lemma derive_truth_failure family k method tree :
  check_truth TrackUpdates 100 family method 1 [] tree (Facts (Some 2) (Some k)) =
    Some only_error -> truth_case family k method tree (Raised 5).
Proof.
  intros Hcheck. eapply derive_truth; first exact Hcheck.
  intros [v|e]; first done. by intros [_ ->].
Qed.

Example positive_payload_can_be_false :
  truth_case TuplePayload StoredLength (Some (BooleanMethod Keep (Some false)))
    measure_on_false (Returned 2%Z).
Proof. by apply derive_truth_value. Qed.

Example boolean_preempts_failing_length :
  truth_case TuplePayload RaisingLength (Some (BooleanMethod Keep (Some true)))
    (truth_program LogicalNot 0) (Returned 0%Z).
Proof. by apply derive_truth_value. Qed.

Example alias_sees_new_slot :
  truth_case TuplePayload StoredLength
    (Some (BooleanMethod (Install (Override 7)) (Some false))) measure_on_false (Returned 7%Z).
Proof. by apply derive_truth_value. Qed.

Example alias_sees_list_growth :
  truth_case ListPayload StoredLength (Some (BooleanMethod AppendSelf (Some false)))
    measure_on_false (Returned 3%Z).
Proof. by apply derive_truth_value. Qed.

Example append_then_raise :
  truth_case ListPayload StoredLength (Some (BooleanMethod AppendSelf None))
    probe_after_test (Raised 5).
Proof. by apply derive_truth_failure. Qed.

Example failing_length_in_truth :
  truth_case ListPayload RaisingLength None (truth_program IsTrue 0) (Raised 5).
Proof. by apply derive_truth_failure. Qed.

Example logical_not_zero_override :
  truth_case TuplePayload (Override 0) None (truth_program LogicalNot 0) (Returned 1%Z).
Proof. by apply derive_truth_value. Qed.

Example test_receiver_twice :
  truth_case ListPayload StoredLength (Some (BooleanMethod AppendSelf (Some false)))
    (if_truth 1 (ThenRun (ReturnConstant 1)) measure_on_false) (Returned 4%Z).
Proof. by apply derive_truth_value. Qed.

(* A false result through the stored-length route learns zero. The
   input has unknown count, so overflow remains possible. *)
Example narrow_on_false :
  check_truth TrackUpdates 100 TuplePayload None 1 [] measure_on_false
    (Facts None (Some StoredLength)) =
    Some (Report (Some (singleton_range 0)) true).
Proof. done. Qed.

Example unknown_method_keeps_both_branches :
  check_truth TrackUpdates 100 TuplePayload None 1 [] (truth_program IsTrue 0)
    (Facts (Some 0) None) = Some (Report (Some (Interval 0 1)) true).
Proof. done. Qed.

Example mutation_requires_a_list :
  check_truth TrackUpdates 100 TuplePayload (Some (BooleanMethod ClearList (Some false)))
    1 [] measure_on_false (Facts (Some 2) (Some StoredLength)) = None.
Proof. done. Qed.

Example failing_test_still_checks_scope :
  check_truth TrackUpdates 100 TuplePayload (Some (BooleanMethod Keep None))
    1 [] (if_truth 0 (ThenRun (ReturnLength 2)) (ThenRun (ReturnConstant 0)))
    (Facts (Some 2) (Some StoredLength)) = None.
Proof. done. Qed.
