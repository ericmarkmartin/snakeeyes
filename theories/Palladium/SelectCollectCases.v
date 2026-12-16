From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage Tracing CheckGraph.
From SnakeEyes.Palladium Require Import Language Sequences Examples Initialization ReturnObject
  Decision DecisionObject TruthSequence TruthExamples TruthMutation ProjectionCaller
  Select SelectRoots SelectUpdate SelectCollect SelectExamples.

(* Initially x is the list [y,y]. The input y also has an independent
   local root. The ledger after the frame contains neither local. *)
Local Notation initial := (initial_state ListPayload).
Local Notation swept rs w r := (projection_boundary rs 5 w r).

Definition collected_choice outside method how y out after :=
  let ask := choose_test method in
  let r := operand_result how 3 y out in
  adequate (Λ := decision_machine (return_model example_model) (result_query ask))
    NotStuck (enter [y;3] [] (short_circuit how tt)) ((initial,None),None)
    (swept_selection outside 100%Z 5 3 y (bool_class method) initial how) ∧
  selected_run example_model ask [y;3] (short_circuit how tt)
    initial (select_steps out) r after.

Lemma collect_choice outside method how y out after :
  rooted (objects initial) outside -> live (objects initial) y ->
  choose_test method tt 3 initial out after ->
  collected_choice outside method how y out after.
Proof.
  intros Houtside Hy Htest. split.
  - apply (selection_collection_safe _ _ _ _ _ _ _ _ receiver_header ListPayload receiver_items).
    + apply check_closed_exact. vm_compute. reflexivity.
    + by apply initial_consistent.
    + exact Houtside.
    + by apply check_live_exact.
    + exact Hy.
    + done.
    + intros [f b] _. by destruct f.
  - apply short_circuit_exact. by exists out.
Qed.

Definition cleared := clear_payload initial 3 receiver_header.

Lemma clearing_choice how y :
  live (objects initial) y ->
  collected_choice ∅ clear_on_test how y (Returned false) cleared.
Proof.
  intros Hy. apply collect_choice; [intros z Hz; multiset_solver|done|].
  apply (boolean_selected 100%Z 5 (bool_class clear_on_test) 3 initial
    (BooleanMethod ClearList (Some false)) _ _ eq_refl).
  exists (Returned tt). split; last done. by exists receiver_header, receiver_items.
Qed.

(* On false, [x or y] returns the now detached item. The swept list
   is gone. The item survives to be inspected by the caller. *)
Example fallback_outlives_list :
  let after := swept ∅ cleared (Returned 4) in
  collected_choice ∅ clear_on_test OrElse 4 (Returned false) cleared ∧
  objects after !! 3 = Some None ∧ payloads (storage after) !! 3 = None ∧
  object_at (objects after) 4 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  intros after. split; first by apply clearing_choice, check_live_exact.
  vm_compute. by repeat split.
Qed.

(* [x and y] returns the empty list. If both operands alias, the
   other connective returns that same list. The old item can retire. *)
Example receiver_outlives_item :
  let after := swept ∅ cleared (Returned 3) in
  collected_choice ∅ clear_on_test AndThen 4 (Returned false) cleared ∧
  collected_choice ∅ clear_on_test OrElse 3 (Returned false) cleared ∧
  payloads (storage after) !! 3 = Some (receiver_header,Published ListPayload []) ∧
  objects after !! 4 = Some None.
Proof.
  intros after. do 2 (split; first by apply clearing_choice, check_live_exact).
  vm_compute. by split.
Qed.

Definition append_error := Some (BooleanMethod AppendSelf None).

Lemma collect_error outside how :
  rooted (objects initial) outside ->
  collected_choice outside append_error how 4 (Raised 5) failure_final.
Proof.
  intros Hroots. apply collect_choice; [done|by apply check_live_exact|].
  by apply (append_boolean 100%Z 5 (bool_class append_error) 3 initial receiver_header receiver_items None).
Qed.

(* The error escapes but neither operand does. A self-edge alone
   cannot keep the list alive. *)
Example exception_outlives_cycle how :
  let after := swept ∅ failure_final (Raised 5) in
  collected_choice ∅ append_error how 4 (Raised 5) failure_final ∧
  payloads (storage failure_final) !! 3 = Some (receiver_header,Published ListPayload [4;4;3]) ∧
  objects after !! 3 = Some None ∧ objects after !! 4 = Some None ∧
  object_at (objects after) 5 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  intros after. split; first by apply collect_error; intros z Hz; multiset_solver.
  vm_compute. by repeat split.
Qed.

Example external_alias_keeps_cycle how :
  let outside := {[+ 3 +]} in
  let after := swept outside failure_final (Raised 5) in
  collected_choice outside append_error how 4 (Raised 5) failure_final ∧
  payloads (storage after) !! 3 = Some (receiver_header,Published ListPayload [4;4;3]) ∧
  object_at (objects after) 4 (ObjectRecord 0 Ordinary ∅ []).
Proof.
  intros outside after. split.
  - apply collect_error. intros z Hz.
    have -> : z = 3 by unfold outside in *; multiset_solver.
    by apply check_live_exact.
  - vm_compute. by split.
Qed.
