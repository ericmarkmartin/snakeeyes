From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Attributes
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding ExpressionTransition
  ExpressionOwnership ExpressionBoundary SuspendedCall StackWP StackRuns
  StackGraph FrameTrace DescriptorGraph SavedGlobalModel GetterHeap GetterModel GetterProgram
  GetterOutcome GetterTyping OperandProgram OperandPrefix OperandOutcome OperandTyping OperandSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph FlowTailCallbacks GetterHistory OperandHistory.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.
Local Notation start abort := (Dispatching 10 (sample_args abort) []).

Definition operand_post abort w log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := access_heap s.1.1.1 in
  r = sample_result abort w ∧ s.2 = pending r ∧
  s.1.1 = (Replaced,operand_log abort w log) ∧
  preserved σ s.1.2 ∧
  heap_closed heap ∧ class_field heap (λ _, []) 2 read_key = Some 11 ∧
  Forall (live heap) (exit_identity r :: 10 :: sample_args abort) ∧
  (returned_live abort r <-> w = Installed false ∧ abort = false).

Section Concrete.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Lemma compiled_operand_link `{!invGS Σ} γ δ :
    ⊢ call_spec (Σ:=Σ) m
      (physical δ (graph_runtime graph γ id (method_resources syms (access_extra γ))))
      (root γ) (stack_call p δ).
  Proof.
    apply (host_callbacks (Σ:=Σ) operand_dispatch access_api no_bits operand_bodies access_plan
      7 ptr syms log_hold operand_unary (λ _ _, eq_refl) γ access_heap (access_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - intros []. apply (descriptor_live access_model 7 15 access_getters).
      intros w. by split; exists (global_plain []).
    - by iIntros (w k raw e _) "$".
    - apply operand_ready.
  Qed.

  (* Retain the suspended caller's roots through the use callback
     on the actual linked stack, including the exceptional result. *)
  Theorem compiled_operand_roots `{!invGS Σ} γ δ use w :
    let saved := sample_pause use in
    let rest := method_resources (Aux:=list nat) syms (access_extra (Σ:=Σ) γ) in
    machine_token (W:=world) (Id:=nat) δ (w,None) -∗
    protected_frame γ graph (private_roots rest) (request_roots saved use [13]) w None -∗
    run (stack_call p δ) (use,[13]) (saved_after γ saved m δ graph rest use [13] w).
  Proof.
    intros saved rest. iIntros "Ht Hframe".
    iApply (suspended_operand γ δ m (stack_call p δ) graph rest use w with "[] Ht Hframe").
    iApply (compiled_operand_link γ δ).
  Qed.

  Theorem compiled_operand_safe abort w log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start abort) (((w,log),σ),None)
      (operand_post abort w log σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=stack_language p) NotStuck (start abort) (((w,log),σ),None)
        (λ out s, s.2 = pending out ∧
          stack_graph_exit m graph 10 (sample_args abort) ((w,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (access_extra γ))
        _ _ _ []).
      - apply access_closed.
      - by apply check_roots_exact; destruct abort.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. apply compiled_operand_link. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    destruct (proj1 (operand_history ptr syms abort w log σ Hlink) _ _ _ Hcall)
      as [-> [-> Hp]].
    unfold operand_post. cbn [fst snd]. do 7 (split; first done).
    apply sample_retention.
  Qed.

  Theorem compiled_operand_returns abort w log σ :
    linked syms σ -> capacity σ (operand_capacity abort w) ->
    ∃ τ, stack_terminates p (start abort) (((w,log),σ),None)
      (sample_result abort w) ((Replaced,operand_log abort w log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (operand_history ptr syms abort w log σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. by rewrite call_termination.
  Qed.
End Concrete.

(* Include the named source, a mixed execution and a universal safety
   result, with the public result identity and private retain history. *)
Theorem compiled_operand_verified abort w :
  let p := compiled_operands handles symbols_here in
  FlowRuns.flow_execution sample_source operand_source_api no_bits (sample_args abort)
    w (sample_result abort w) Replaced ∧
  (∃ τ, stack_terminates p (start abort) (((w,[]),initial_c),None)
    (sample_result abort w) ((Replaced,operand_log abort w []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck (start abort) (((w,[]),initial_c),None)
    (operand_post abort w [] initial_c).
Proof.
  split; first by apply source_sample. split.
  - apply (compiled_operand_returns _ _ _ _ _ _ methods_linked), empty_capacity.
    by destruct w as [[|]|], abort; vm_compute.
  - by apply compiled_operand_safe, methods_linked.
Qed.

Theorem compiled_pause_verified abort :
  let use := operand_user abort in
  compiled_pause handles symbols_here abort [] initial_c ∧
  sweep_keeps (pause_roots use) ∧ ¬sweep_keeps (no_temporary use).
Proof.
  split; last exact (proj2 (pause_liveness abort)).
  apply compiled_pause_reached; first apply methods_linked.
  by apply empty_capacity; vm_compute.
Qed.
