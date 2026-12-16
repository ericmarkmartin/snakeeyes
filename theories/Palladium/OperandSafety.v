From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing
  Result Effects Attributes Interop CallStack.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding Expression ExpressionTransition
  ExpressionOwnership ExpressionBoundary FrameControl StackWP StackGraph StackRuns StackPrefix
  SuspendedCall GetterHeap GetterProgram GetterOutcome GetterTyping
  OperandProgram OperandOutcome OperandPrefix OperandTyping.

Local Open Scope nat_scope.

Definition sweep_keeps (xs : list nat) :=
  live (sweep (access_heap Replaced) (list_to_set_disj xs)) 14.

Lemma only_operand xs :
  Forall (live (access_heap Replaced)) xs -> (sweep_keeps xs <-> 14 ∈ xs).
Proof.
  intros Hlive. unfold sweep_keeps. rewrite descriptor_sweep.
  - by rewrite elem_of_list_to_set_disj.
  - intros y. rewrite elem_of_list_to_set_disj. by apply Forall_forall.
Qed.

Definition pause_roots use := 10 :: 9 :: request_roots (sample_pause use) use [13].
Definition no_temporary use :=
  10 :: 9 :: request_roots (FrameSave sampled_table (sample_inputs use)
    [ObjectValue 22] [ExpressionMachine.InvokeObject 2]) use [13].

(* Include the outer function and code object, all input and pool
   slots, and the current call's loans. Removing just the stored first
   argument changes the result of tracing. *)
Theorem pause_liveness abort :
  let use := operand_user abort in
  stack_prefix operand_stack (Dispatching 10 (sample_args abort) []) (Installed false,None)
    (Dispatching use [13] [inl (inl (sample_pause use,operand_code Sample))]) (Replaced,None) ∧
  sweep_keeps (pause_roots use) ∧ ¬sweep_keeps (no_temporary use).
Proof.
  intros use. split; first apply abstract_pause.
  rewrite !only_operand; try by apply check_roots_exact; destruct abort.
  unfold use. destruct abort; cbn; rewrite !elem_of_cons elem_of_nil; naive_solver.
Qed.

(* The current entry cannot consume the suspended frame's root.
   The proof applies to every implementation satisfying call_spec,
   including one that raises or reenters other code. *)
Section Call.
  Context {W Frame Native : Type} `{!objectsG Σ nat, !ghost_varG Σ (machine_state W nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable m : call_semantics W nat nat Frame Native.
  Variable entry : binding Σ (nat * list nat) (api_result nat nat).
  Variable heap : W -> object_heap nat.
  Variable extra : W -> option nat -> iProp Σ.
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation frame := (protected_frame γ heap (private_roots extra)).
  Theorem suspended_operand use w :
    call_spec m (physical δ core) (root γ) entry -∗ token (w,None) -∗
    frame (request_roots (sample_pause use) use [13]) w None -∗
    run entry (use,[13]) (saved_after γ (sample_pause use) m δ heap extra use [13] w).
  Proof. apply invoke_suspended. Qed.
End Call.

Definition returned_live abort out := sweep_keeps (exit_identity out :: 10 :: sample_args abort).
Lemma sample_retention abort w :
  returned_live abort (sample_result abort w) <-> w = Installed false ∧ abort = false.
Proof.
  unfold returned_live. rewrite only_operand.
  - destruct w as [[|]|], abort; cbn; rewrite !elem_of_cons elem_of_nil; naive_solver.
  - apply check_roots_exact. by destruct w as [[|]|], abort.
Qed.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state access_state nat)].
Local Notation start abort := (Dispatching 10 (sample_args abort) []).
Local Notation machine := (stack_language operand_stack).

Theorem operand_safe abort w :
  let answer := sample_result abort w in
  adequate (Λ:=machine) NotStuck (start abort) (w,None)
    (λ out σ, out = answer ∧ σ = (Replaced,pending out) ∧
      heap_closed (access_heap Replaced) ∧
      Forall (live (access_heap Replaced)) (exit_identity out :: 10 :: sample_args abort) ∧
      (returned_live abort out <-> w = Installed false ∧ abort = false)) ∧
  stack_terminates operand_stack (start abort) (w,None) answer Replaced.
Proof.
  intros answer. split; last by rewrite call_termination; apply operand_sample.
  have Hsafe := graph_stack_safe operand_stack operand_semantics access_heap resources
    access_extra 10 (sample_args abort) w [] (access_closed w)
    (ltac:(apply check_roots_exact; by destruct abort))
    (ltac:(by iIntros (γ) "H _ _"; iFrame)) (λ _ γ δ, linked_operands γ δ).
  destruct Hsafe as [Hdone Hsteps]. constructor; last done.
  intros rest [u e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hstep & Hclosed & Hlive).
  cbn [fst snd] in He,Hstep,Hclosed,Hlive.
  apply (operand_sample abort w) in Hstep as [-> ->]. subst e.
  split; first done. split; first done. split; first done. split; first done.
  apply sample_retention.
Qed.
