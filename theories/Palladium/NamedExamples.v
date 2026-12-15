From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Measurements Examples RegisterExamples
  StateExamples ItemExamples Handling HandlingExamples Named Lowering Correspondence.

Local Open Scope string_scope.

Definition named_safe family (body : named string hook) φ :=
  adequate (Λ := named_machine (Name := string) example_model) NotStuck
    (NamedFrame [("x",3)] [] body) (initial_state family,None) φ.

Lemma lift_example family body c φ :
  lower ["x"] [] body = Some c ->
  state_safe family c φ ->
  named_safe family body φ.
Proof. apply (lift_lowered example_model [("x",3)] [] body c). Qed.

(* The first goal computes the instruction tree. The second checks
   the Iris proof of the resulting program from the initial heap. *)
Local Ltac lower_example := eapply lift_example; [reflexivity|].

Definition named_alias f : named string hook :=
  NCopy "y" "x" (NCall f "y" (NReturnLength "x")).

Lemma named_alias_compiles f :
  lower ["x"] [] (named_alias f) = Some (alias_then_length f).
Proof. done. Qed.

Example named_alias_appends :
  named_safe ListPayload (named_alias AppendSelf) (λ out _, out = Returned 3%Z).
Proof. lower_example. exact mutable_list_alias. Qed.

Example named_alias_overrides :
  named_safe TuplePayload (named_alias (Install (Override 7))) (λ out _, out = Returned 7%Z).
Proof. lower_example. exact tuple_subclass_override. Qed.

Definition named_measure first second chosen : named string hook :=
  NCopy "y" "x" (NBindLength first "x"
    (NCall AppendSelf "y" (NBindLength second "x" (NReturnScalar chosen)))).

Example named_measure_keeps_old :
  named_safe ListPayload (named_measure "before" "after" "before")
    (saved_exit ListPayload [4;4;3] StoredLength).
Proof. lower_example. exact saved_list_and_self_edge. Qed.

(* Two scalar bindings shadow each other. At each length operation
   the object named x is still the original object. *)
Example named_scalar_shadows :
  named_safe ListPayload (named_measure "x" "x" "x") (λ out _, out = Returned 3%Z).
Proof. lower_example. exact list_fresh_length. Qed.

Definition named_classify :=
  NCopy "y" "x" (NCall Reconfigure "y" (NBindLength "n" "x"
    (NIfZero "n" (NReturnConstant (-1)) (NReturnScalar "n")))).

Example named_branch :
  named_safe TuplePayload named_classify (λ out _, classified 100%Z 5 out).
Proof. lower_example. exact branch_on_dynamic_length. Qed.

Definition named_detach :=
  NBindItem "y" "x" 0 (NCall ClearList "x" (NCall InspectRecord "y" (NReturnConstant 0))).

Example named_retains_item :
  named_safe ListPayload named_detach detached_exit.
Proof. lower_example. exact inspect_detached_item. Qed.

Definition named_recover :=
  NTryCall MayFail "x" (NReturnConstant 1) "error"
    (NCall InspectRecord "error" (NReturnConstant 0)).

Example named_captures_exception :
  named_safe TuplePayload named_recover
    (checked_exit (λ out, out = Returned 1%Z ∨ out = Returned 0%Z)).
Proof. lower_example. exact recovered_callback. Qed.

Definition named_restore :=
  NTryCall AbortCall "x" (NReturnConstant 0) "outer"
    (NTryCall AbortCall "x" (NReturnConstant 1) "inner" (NRaiseLocal "outer")).

Example named_raises_older :
  named_safe TuplePayload named_restore (checked_exit (λ out, out = Raised 5)).
Proof.
  lower_example. apply check_exits. intros γ η δ.
  eapply try_unchanged; [apply always_fails|reflexivity|done|]. intros _.
  eapply try_unchanged; [apply always_fails|reflexivity|done|]. intros _.
  apply restore_fault; first done. by iIntros (w) "_".
Qed.

Example reject_missing_name :
  lower ["x"] [] (NReturnLength (F := hook) "y") = None ∧
  lower ["x"] [] (NReturnScalar (F := hook) "x") = None ∧
  lower ["x"] [] (NTryCall MayFail "x" (NRaiseLocal "error") "error" (NReturnConstant 0)) = None.
Proof. done. Qed.
