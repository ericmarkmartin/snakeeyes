From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition FrameBody FrameSteps FrameChecked StackWP StackRuns StackGraph
  StackProgram SortCheck SortLegacy NestedCalls NestedGraph.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms CallbackProjection
  NestedExecution NestedSafety NormalizedCallbacks NormalizedSafety.

Local Open Scope nat_scope.

Section Example.
  Variable depth : nat.
  Variable fails : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation choose := (route_at depth).
  Local Notation bodies := (nested_bodies depth fails).
  Definition lowered_nested := normalized_methods choose nested_api bodies 7 ptr syms log_retain.
  Local Notation p := lowered_nested.
  Local Notation start := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation result := (nested_result fails).
  Local Notation graph := (nest_heap depth tt).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((unit * list nat) * state) nat)].
  Local Definition empty (_ : object_names) (_ : unit) (_ : option nat) : iProp Σ := emp.

  Lemma nested_analyzed f xs w key :
    choose f xs w = PythonFrame key -> is_Some (analyze_frame (bodies key) (length xs)).
  Proof.
    intros Hsel. destruct (nest_checks depth fails _ _ _ _ Hsel) as [Hcheck _].
    apply check_frame_analysis in Hcheck as (ops & Hcode & _). by exists ops.
  Qed.

  (* The normalized frames suspend at the real C calls. The original
     call and history proofs remain applicable on every returning path. *)
  Theorem lowered_nested_safe log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (((tt,log),σ),None)
      (λ r s, r = result ∧ s.2 = pending result ∧ s.1.1.2 = retained_result fails log ∧
        preserved σ s.1.2 ∧ heap_closed graph ∧
        Forall (live graph) [exit_identity r;13;10;thunk_id depth]).
  Proof.
    intros Hlink.
    have Hready : ∀ γ k f xs w, choose f xs w = PythonFrame k ->
      FrameBody.stack_frame_ready (FrameSteps.replace_calls nested_api
        (call (stack_semantics (nested_program depth fails)))) bodies
        (stack_semantics (nested_program depth fails)) γ (nest_heap depth) (empty γ) k f xs w.
    { intros γ k f xs w Hsel. destruct (nest_checks depth fails _ _ _ _ Hsel) as [Hcheck Hlive].
      by apply checked_on_stack. }
    destruct (normalized_adequate choose nested_api bodies 7 ptr syms log_retain (nest_heap depth)
      (λ f xs _, nested_arity depth f xs) (λ _ _, eq_refl)
      (λ w, nest_live depth w 7 ltac:(lia)) nested_analyzed Σ empty
      ltac:(by iIntros (γ w) "_"; iModIntro) Hready
      13 [10;thunk_id depth] tt [] log σ (nest_closed _ _) (nest_inputs depth tt)
      ltac:(by iIntros (γ) "_ _ _"; iModIntro) Hlink) as [Hdone Hsteps].
    constructor; last done.
    intros rest [[[[] next] τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hstable & Hcall & Habstract & Hheap & Hlive).
    apply (nested_exact depth fails r) in Habstract as ->.
    destruct (proj1 (nested_trace depth fails ptr syms log σ Hlink)
      _ _ _ Hcall) as [_ ->]. done.
  Qed.

  Theorem lowered_nested_returns log σ :
    linked syms σ -> capacity σ (S (S depth)) ->
    ∃ τ, stack_terminates p start (((tt,log),σ),None)
      result ((tt,retained_result fails log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (nested_returns depth fails ptr syms log σ Hlink Hspace) as (τ & Hrun & Hp).
    exists τ. split; last done. apply call_termination in Hrun. apply call_termination.
    by apply (normalized_methods_agree choose nested_api bodies 7 ptr syms log_retain
      nested_analyzed).
  Qed.
End Example.
