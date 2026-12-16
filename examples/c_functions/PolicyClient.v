From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns StackGraph
  StackProgram CallbackFrames NestedCalls NestedGraph NestedFrames.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms CallbackProjection
  NestedExecution NestedSafety PolicyAllocations PolicySafety PolicyTrace PolicyCost.

Local Open Scope nat_scope.

Section Program.
  Variable depth : nat.
  Variable fails : bool.
  Variable enabled : PythonCallbacks.policy unit nat.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (policy_methods depth fails enabled ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation args := [10;thunk_id depth].
  Local Notation start := (Dispatching 13 args []).
  Local Notation result := (nested_result fails).
  Local Notation pairs := (callback_pairs depth fails enabled).
  Local Notation graph := (nest_heap depth tt).

  (* Every reachable state is safe, without assuming a particular
     allocator choice or an a priori source recursion bound. *)
  Theorem policy_safe log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (((tt,log),σ),None)
      (λ r s, r = result ∧ s.2 = pending result ∧
        s.1.1.2 = policy_log fails enabled log ∧
        record_count s.1.2 = record_count σ + 2 * pairs ∧
        preserved σ s.1.2 ∧ heap_closed graph ∧
        Forall (live graph) (exit_identity r :: 13 :: args)).
  Proof.
    intros Hlink.
    destruct (policy_adequate (route_at depth) nested_api (nested_bodies depth fails)
      7 callback_code_id enabled ptr syms log_retain (nest_heap depth)
      13 args tt log σ (λ f xs _, nested_arity depth f xs) (λ _ _, eq_refl)
      (λ w, nest_live depth w 7 ltac:(lia)) (nest_checks depth fails)
      (framed_available depth enabled) (nest_closed _ _) (nest_inputs depth tt) Hlink)
      as [Hrun Hsafe].
    constructor; last done.
    intros rest [[[[] next] τ] err] r Hsteps.
    destruct (Hrun rest _ r Hsteps) as (He & Hp & Hcall & Hhigh & Hg & Hlive).
    apply (nested_exact depth fails r) in Hhigh as ->.
    destruct (policy_trace depth fails enabled ptr syms log) as [[Htrace _] Hcount].
    have Hrecords := Hcount σ Hlink _ _ _ Hcall.
    destruct (proj1 (Htrace σ Hlink) _ _ _ Hcall) as [_ [[= ->] _]]. done.
  Qed.

  Theorem policy_returns log σ :
    linked syms σ -> capacity σ pairs ->
    ∃ τ, stack_terminates p start (((tt,log),σ),None)
      result ((tt,policy_log fails enabled log),τ) ∧
      record_count τ = record_count σ + 2 * pairs ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (policy_trace depth fails enabled ptr syms log) as [[Htrace _] Hcount].
    destruct (proj2 (Htrace σ Hlink) Hspace) as (τ & Hcall & Hp).
    exists τ. rewrite call_termination. split; first done.
    split; last done. exact (Hcount σ Hlink _ _ _ Hcall).
  Qed.

  (* Compare actual terminating executions with the unmodified
     abstract program, hiding just the native bookkeeping. *)
  Corollary policy_agreement log σ r :
    linked syms σ -> capacity σ pairs ->
    (stack_terminates (nested_program depth fails) start (tt,None) r tt <->
      ∃ t, stack_terminates p start (((tt,log),σ),None) r t).
  Proof.
    intros Hlink Hspace. rewrite call_termination nested_exact. split.
    - intros ->. destruct (policy_returns log σ Hlink Hspace) as (τ & H & _). by eexists.
    - intros ([[[] next] τ] & Hrun). rewrite call_termination in Hrun.
      destruct (policy_trace depth fails enabled ptr syms log) as [[Htrace _] _].
      exact (proj1 (proj1 (Htrace σ Hlink) _ _ _ Hrun)).
  Qed.
End Program.

(* With no native callbacks the machine never consults C memory.
   The private state is unchanged even without a linking hypothesis. *)
Theorem python_only depth fails ptr syms log σ r t :
  stack_terminates (policy_methods depth fails PythonCallbacks.all ptr syms)
    (Dispatching 13 [10;thunk_id depth] []) (((tt,log),σ),None) r t <->
  r = nested_result fails ∧ t = ((tt,log),σ).
Proof.
  destruct (policy_trace depth fails PythonCallbacks.all ptr syms log) as [[_ Hlocal] _].
  specialize (Hlocal (python_pairs depth fails) σ). rewrite python_retains in Hlocal.
  rewrite call_termination. apply Hlocal.
Qed.
