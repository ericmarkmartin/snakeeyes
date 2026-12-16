From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallExecution CheckGraph.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  FrameSteps Block BlockRuns Lockstep Phases HeldCalls HeldSample HeldLiveness
  HeldOrigins HeldGraph HeldRefinement HeldFrame HeldSource
  GetterHeap GetterProgram GetterTyping OperandProgram OperandOutcome.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety RetryBounds OperandHistory OperandProjection OperandVerification
  HeldHistory HeldVerification.

Local Open Scope nat_scope.
Local Notation world := ((access_state * list nat) * state)%type.

Section Source.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_operands ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation api := (operand_binding ptr syms).
  Local Notation graph := (method_heap (Aux:=list nat) access_heap).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  (* Each return may choose a different dead allocation record.
     The same byte capacity remains available for the next call. *)
  Lemma compiled_represents choices w log σ :
    linked syms σ -> capacity σ 1 ->
    represents_calls erase operand_calls (call m) (samples choices) ((w,log),σ).
  Proof.
    induction choices as [|b more IH] in w,log,σ |- *; first done.
    intros Hlink Hspace.
    destruct (operand_history ptr syms b w log σ Hlink) as [Hall Hex].
    split.
    - intros r u. split.
      + intros Hr. apply (operand_sample b w) in Hr as [-> ->].
        have Hcap : operand_capacity b w ≤ 1 by destruct w as [[|]|],b; cbn; lia.
        destruct (Hex (capacity_down _ _ _ Hcap Hspace)) as (τ & Hrun & Hp).
        by eexists.
      + intros (t & Hcall & <-). exact (proj1 (project_operands ptr syms _ _ _ _ _ Hcall Hlink)).
    - intros y [[u saved] τ] Hy.
      destruct (Hall _ _ _ Hy) as (_ & _ & Hp).
      apply IH; [by eapply preserved_link|by eapply capacity_after].
  Qed.

  Theorem source_refinement choices mode w log σ post :
    linked syms σ -> capacity σ 1 ->
    evaluate_block operand_effective mode (Many.source choices) Many.args w post <->
    evaluate_block api mode (Many.source choices) Many.args ((w,log),σ)
      (λ r t, post r (erase t)).
  Proof.
    intros Hlink Hspace.
    exact (plan_refinement erase operand_effective api _ _ _ _ mode ((w,log),σ) post
      (Many.checked choices) (compiled_represents choices w log σ Hlink Hspace)).
  Qed.

  (* This proof also holds for a zero-length sequence and retains
     both possible use operands even if one is never selected. *)
  Theorem lexical_safe choices w log σ :
    let client := held_client ptr syms choices in
    let inputs := caller_roots (Many.source choices) Many.args in
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine client)) NotStuck
      (job_start client) (((w,log),σ),None)
      (λ out τ, held_exit m graph inputs 2 (samples choices) ((w,log),σ) out τ ∧
        block_execution (Many.source choices) api Many.args ((w,log),σ) out.2 τ.1).
  Proof.
    intros client inputs Hlink.
    apply (plan_graph_safe p m graph resources (λ γ,method_resources syms (access_extra γ))
      (extended_api (Aux:=list nat) access_api) _ _ _ _ _ [] (Many.checked choices)).
    - apply access_closed.
    - apply check_roots_exact. done.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ. apply compiled_operand_link.
  Qed.
End Source.

(* The unbounded family has a source-level witness and a universal
   specification. Both include the actual generated Echo body. *)
Theorem lexical_late n mode post :
  evaluate_block (operand_binding handles symbols_here) mode
    (Many.source (late_failure n)) Many.args ((Installed false,[]),initial_c)
    (λ r t, post r (erase t)) <->
  post (Raised 7) Replaced.
Proof.
  rewrite -(source_refinement _ _ _ _ _ _ _ _ methods_linked
    (empty_capacity 1 ltac:(by vm_compute))) Many.observed late_locals. done.
Qed.
