From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Indexed CheckGraph.
From SnakeEyes.Palladium Require Import Language Named Examples Counterexamples NamedExamples
  Sequences Safety Analysis Infer InferAdequacy InferExamples SharedLength ObservedLength
  SlotProgram SlotBinding SlotExamples SelectedSlot Identity PairAnalysis PairBootstrap PairExamples.

Local Open Scope string_scope.

Definition after_raising :=
  install_slot (initial_state TuplePayload) 3 RaisingLength.

(* Both exits have the same indicator and keep the same tuple.
   Only one receiver resolves a method and enters a raising body. *)
Theorem installed_and_absent limit :
  storage after_raising = storage after_missing ∧
  effective_slot after_missing 3 = None ∧
  selected_method limit 5 after_raising 3 RaisingLength (Raised 5) ∧
  size_action (named_slots limit 5) 3 after_missing (Raised 5) after_missing ∧
  size_action (named_slots limit 5) 3 after_raising (Raised 5) after_raising.
Proof.
  split; first done. split; first done. split; first by apply raising_method.
  split; by apply body_dispatch, size_exact.
Qed.

Theorem raising_trace limit :
  slot_client_trace limit TuplePayload (Install RaisingLength) (Raised 5) (after_raising,Some 5) ∧
  slot_trace limit 5 RaisingLength 3 after_raising (Raised 5) after_raising 3.
Proof.
  split.
  - exact (run_slot_client limit TuplePayload (Install RaisingLength) after_raising
      (conj eq_refl eq_refl)).
  - exact (proj1 (slot_computes limit 5 after_raising 3 RaisingLength eq_refl)).
Qed.

Theorem raising_client_safe limit :
  adequate (Λ := named_machine (Name := string) (named_slots limit 5)) NotStuck
    (size_program (Install RaisingLength)) (initial_state TuplePayload,None)
    (size_exit limit 5 3 receiver_header TuplePayload receiver_items (Some RaisingLength)).
Proof. apply slot_client_safe. constructor. Qed.

(* Once the caller has installed this known method, neither scalar
   branch is reachable. A footprint without the replacement value
   conservatively keeps both branches and the exceptional exit. *)
Example raising_checker :
  named_safe TuplePayload (classify_after (Install RaisingLength))
    (λ out σ, admits 5 only_error out ∧ exit_valid objects out σ).
Proof. apply (checked_example TrackUpdates). reflexivity. Qed.

Example unknown_replacement :
  analyze_named ForgetWrites 100%Z TuplePayload "x" (starting_facts receiver_items)
    (classify_after (Install RaisingLength)) =
  Some (Report (Some (Interval 40 80)) true).
Proof. reflexivity. Qed.

Example saved_value_survives :
  named_safe TuplePayload
    (NCopy "y" "x" (NBindLength "old" "x"
      (NCall (Install RaisingLength) "y" (NReturnScalar "old"))))
    (λ out σ, out = Returned 2%Z ∧ exit_valid objects out σ).
Proof. apply (checked_value TrackUpdates). reflexivity. Qed.

(* Installation changes a class, even when the two arguments denote
   distinct lists. An unrelated class keeps its numeric method. *)
Definition raise_on_b : named string paired_call :=
  NCall (ApplyHook (Install RaisingLength)) "b" (NReturnLength "a").

Example class_failure_reports :
  test_pair TrackUpdates true raise_on_b = Some only_error ∧
  test_pair TrackUpdates false raise_on_b = Some (single_value 2%Z) ∧
  test_pair TrackUpdates true (guarded_update (Install RaisingLength) "a") =
    Some (Report (Some (singleton_range 2)) true).
Proof. done. Qed.

Example separate_class_returns :
  pair_safe false 7 raise_on_b 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

Example shared_class_raises :
  let start := pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7) in
  adequate (Λ := named_machine (paired_model 100%Z 5 receivers)) NotStuck
    (NamedFrame [("a",3);("b",7)] [] raise_on_b) (start,None)
    (λ out σ, out = Raised 5 ∧ exit_valid objects out σ).
Proof.
  intros start. eapply (pair_report_sound TrackUpdates 100%Z 5 (two_lists true 7)
    receivers (pair_headers true) pair_kinds (pair_rows 7) "a" "b") with (r := only_error);
    [done| |done|done| |done|].
  - by apply check_closed_exact.
  - by apply check_live_exact.
  - by intros [z|e] Hout; last destruct Hout as [_ ->].
Qed.
