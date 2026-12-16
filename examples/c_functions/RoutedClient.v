From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackRuns StackGraph
  CallbackFrames SavedGlobalModel SavedGlobalGraph SavedGlobalProgram RoutedField RoutedTyping
  RoutedSafety RoutedAnalysis.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NormalizedCallbacks PolicyAllocations PolicyOpen RoutedHistory.

Local Open Scope nat_scope.
Import FieldDispatch.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((binding_state * dispatch_log) * state) nat)].

Section Client.
  Variable enabled : PythonCallbacks.policy binding_state nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_field enabled ptr syms).
  Local Notation start := (Dispatching 3 inputs []).
  Local Notation low := (stack_semantics (direct_field enabled ptr syms)).
  Local Notation graph := (binding_heap EchoInstalled).
  Local Notation state0 w log σ := (((w,log),σ),None).
  Local Notation records w σ :=
    (record_count σ + 2 * total_entries enabled w).

  Theorem compiled_field_safe w log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (state0 w log σ)
      (λ r s, r = switch_answer w ∧ s.2 = pending r ∧ s.1.1.1 = EchoInstalled ∧
        s.1.1.2 = dispatch_history enabled w log ∧
        record_count s.1.2 = records w σ ∧ preserved σ s.1.2 ∧
        heap_closed graph ∧ Forall (live graph) (exit_identity r :: 3 :: inputs)).
  Proof.
    intros Hlink.
    destruct (policy_open_safe select binding_api bodies 7 code enabled ptr syms
      log_dispatch unary (λ _ _,eq_refl) routed_analyzed binding_heap
      (λ w,ex_intro _ (global_plain []) eq_refl)
      (routed_code enabled) resources routed_extra
      ltac:(by iIntros (γ v) "$") routed_ready
      3 inputs w [6] log σ (binding_closed w) (routed_inputs w)
      ltac:(by iIntros (γ) "H _ [Hcode _]"; iModIntro; iFrame) Hlink) as [Hdone Hstep].
    constructor; last done. intros rest [[[v next] τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hp & Hcall & Hpublic & Hg & Hroots).
    destruct (field_history enabled ptr syms w log) as [[Htrace _] Hcount].
    have Hrecords := Hcount σ Hlink _ _ _ Hcall.
    destruct (proj1 (Htrace σ Hlink) _ _ _ Hcall) as [-> [[= -> ->] _]]. done.
  Qed.

  Lemma compiled_field_run w log σ r t :
    stack_terminates p start (state0 w log σ) r t <->
    call low 3 inputs ((w,log),σ) r t.
  Proof.
    rewrite call_termination. apply (normalized_methods_agree
      (field_choice enabled) binding_api field_bodies 7 ptr syms log_dispatch).
    apply inserted_analysis. apply routed_analyzed.
  Qed.

  Theorem compiled_field_returns w log σ :
    linked syms σ -> capacity σ (required_pairs enabled w) ->
    ∃ τ, stack_terminates p start (state0 w log σ) (switch_answer w)
        ((EchoInstalled,dispatch_history enabled w log),τ) ∧
      record_count τ = records w σ ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (field_history enabled ptr syms w log) as [[Htrace _] Hcount].
    destruct (proj2 (Htrace σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. rewrite compiled_field_run. split; first done.
    split; last done. exact (Hcount σ Hlink _ _ _ Hrun).
  Qed.

  (* A stale pre-getter prediction must account for this private
     history, even though both bodies implement the same public Echo. *)
  Corollary exact_history w log σ r t next τ :
    linked syms σ ->
    stack_terminates p start (state0 w log σ) r ((t,next),τ) ->
    next = dispatch_history enabled w log ∧ record_count τ = records w σ.
  Proof.
    intros Hlink Hrun. apply compiled_field_run in Hrun.
    destruct (field_history enabled ptr syms w log) as [[Htrace _] Hcount].
    split; last exact (Hcount σ Hlink _ _ _ Hrun).
    by destruct (proj1 (Htrace σ Hlink) _ _ _ Hrun) as [_ [[= _ ->] _]].
  Qed.
End Client.
