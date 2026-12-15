From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Indexed Result.
From SnakeEyes.Palladium Require Import Language Scope Sequences Measurements Retention Examples
  ItemExamples HandlingExamples.

Example examples_in_scope :
  check_scope 1 0 (measure_twice AppendSelf (ReturnScalar 1)) = true ∧
  check_scope 1 0 (read_clear_use 0 (ReturnConstant 0)) = true ∧
  check_scope 1 0 fallible_call = true ∧
  check_scope 1 0 classify_length = true.
Proof. done. Qed.

(* The callback source is a local index, even if a register exists at
   that index. The raw payload offset is independent of both stacks. *)
Example separate_stacks :
  check_scope 1 0 (BindLength 0 (BindLength 0 (Call Keep 1 (ReturnScalar 0)))) = false ∧
  check_scope 1 0 (Copy 0 (Call Keep 1 (ReturnScalar 0))) = false ∧
  check_scope 1 0 (BindItem (F := hook) 0 (-1) (ReturnConstant 0)) = true.
Proof. done. Qed.

Example checked_invalid_exception :
  check_scope 1 0 (RaiseLocal (F := hook) 0) = true ∧
  stuck (Λ := palladium example_model) (Running [3] (RaiseLocal 0)) (initial_state TuplePayload,None).
Proof. split; first done. apply ordinary_object_cannot_be_raised. Qed.

Example checked_unsupported_callback :
  let body := Call ClearList 0 (ReturnConstant 0) in
  check_scope 1 0 body = true ∧
  stuck (Λ := palladium example_model) (Running [3] body) (initial_state TuplePayload,None).
Proof.
  intros body. split; first done. apply not_not_stuck. rewrite not_stuck_iff.
  intros [_ [_ Hclear]].
  destruct (Hclear 3 eq_refl) as (r & after & header & items & Hrow & _).
  discriminate.
Qed.

(* A conservative check considers the success continuation even
   when the read is known to fail. *)
Example safe_unchecked_continuation :
  check_scope 1 0 (BindItem (F := hook) 0 2 (ReturnScalar 0)) = false ∧
  state_safe TuplePayload (BindItem 0 2 (ReturnScalar 0)) (missed_index TuplePayload).
Proof. split; first done. apply miss_skips_unbound_register. Qed.

Example dynamic_operands q τ :
  rtc (erased_step (Λ := palladium example_model))
    ([Running [3] classify_length], (initial_state TuplePayload,None)) ([q],τ) ->
  operands_present q.
Proof.
  intros Hrun. have Hok : scoped (Running [3] classify_length) by done.
  exact (proj1 (scope_sound example_model _ _ _ _ Hok Hrun)).
Qed.
