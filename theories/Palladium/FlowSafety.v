From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionMachine
  ExpressionFrame ExpressionTransition ExpressionBoundary StackWP StackGraph StackRuns StackProgram
  FrameTrace SortServices SegmentOperands NestedGraph Flow FlowControl FlowBody FlowServices
  FlowProgram FlowCases.

Local Notation heap := (nest_heap O).
Local Notation python := (flow_participant choice_api decode_bit choice_body).
Local Notation native := (callbacks (W:=unit) (reject_call 7)).
Definition choice_extra {Σ} (_ : object_names) (_ : unit) (_ : option nat) : iProp Σ := emp.

Lemma choice_unary f xs w k :
  choice_dispatch f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  destruct xs as [|x [|flag [|fn [|y xs]]]]; try done.
  - intros. by exists x.
  - unfold choice_dispatch. by destruct (Nat.eqb f 10), (decode_bit flag).
Qed.

Lemma choice_ready `{!objectsG Σ nat} γ key f xs w :
  choice_dispatch f xs w = PythonFrame key ->
  flow_ready (Σ:=Σ) choice_api decode_bit choice_body python choice_dispatch native
    key γ heap (choice_extra γ) xs w.
Proof.
  destruct key. intros (x & flag & fn & ->)%choice_resolved.
  exists saving_routes. split; first done. split.
  - change (Forall (live (heap w)) [9]). constructor; last done. apply nest_live. lia.
  - unfold saving_routes.
    eapply require_binding.
    + apply (summary_loaded _ _ _ _ _ _ _ _ (ObjectValue x)).
      apply LoadsNext; try done. constructor.
    + intros v t [-> ->]. eapply require_decision.
      * apply (summary_loaded _ _ _ _ _ _ _ _ (ObjectValue (bit_object flag))).
        apply LoadsNext; try done. constructor.
      * intros v t [-> ->]. exists flag. split; first apply known_bit.
        destruct flag; by apply no_services.
Qed.

Lemma linked_choice `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state unit nat)} γ δ :
  ⊢ call_spec (Σ:=Σ) choice_calls
    (physical δ (graph_runtime heap γ id (choice_extra γ))) (root γ) (stack_call choice_program δ).
Proof.
  apply (link_flow_stack choice_dispatch choice_api decode_bit choice_body 7 γ heap
    (choice_extra γ) δ).
  - exact choice_unary.
  - intros w. apply nest_live. lia.
  - by iIntros (w) "$".
  - apply choice_ready.
Qed.

Local Definition resources : gFunctors := #[invΣ; objectsΣ nat; ghost_varΣ (machine_state unit nat)].
Local Notation start xs := (Dispatching 10 xs []).

(* Every argument occurrence has a root. In particular the saved
   operand need not be distinct from the test or from the exception. *)
Theorem choice_safe x flag fn :
  x ≤ 17 -> fn ≤ 17 ->
  let args := choice_args x flag fn in
  adequate (Λ:=stack_language choice_program) NotStuck (start args) (tt,None)
    (λ r σ, r = choice_output x flag fn ∧ σ = (tt,pending r) ∧
      Forall (live (heap tt)) (exit_identity r :: 10 :: args)) ∧
  stack_terminates choice_program (start args) (tt,None) (choice_output x flag fn) tt.
Proof.
  intros Hx Hfn args. split; last by rewrite call_termination choice_outcome.
  have H : adequate (Λ:=stack_language choice_program) NotStuck (start args) (tt,None)
      (λ r σ, σ.2 = pending r ∧ stack_graph_exit choice_calls heap 10 args tt r σ.1).
  { apply (graph_stack_safe choice_program choice_calls heap resources choice_extra _ _ _ []).
    - apply nest_closed.
    - unfold args, choice_args. cbn [app]. destruct flag; repeat constructor; apply nest_live; simpl; lia.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ. apply linked_choice. }
  destruct H as [Hdone Hsteps]. constructor; last done.
  intros rest [[] e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
  apply (choice_outcome x flag fn tt) in Hcall as [-> _]. by cbn in He; subst.
Qed.

Example alias_skipped :
  stack_terminates choice_program (start [1;1;1]) (tt,None) (Returned 1) tt.
Proof. exact (proj2 (choice_safe 1 false 1 ltac:(lia) ltac:(lia))). Qed.
Example alias_entered :
  stack_terminates choice_program (start [2;2;2]) (tt,None) (Raised 7) tt.
Proof. exact (proj2 (choice_safe 2 true 2 ltac:(lia) ltac:(lia))). Qed.
Example alias_pending :
  stack_terminates choice_program (start [7;2;7]) (tt,None) (Raised 7) tt.
Proof. exact (proj2 (choice_safe 7 true 7 ltac:(lia) ltac:(lia))). Qed.
Example alias_retained :
  stack_terminates choice_program (start [2;2;8]) (tt,None) (Returned 2) tt.
Proof. exact (proj2 (choice_safe 2 true 8 ltac:(lia) ltac:(lia))). Qed.
