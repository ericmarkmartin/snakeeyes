From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph
  StackRuns ForcedCalls BlockProgram SavedGlobalModel BoxedModel BoxedHeap BoxedSupport
  NestedMeasure NestedExpanded NestedCompression NestedCaller NestedOwnership.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Section Safety.
  Variable profile : measurement_profile.
  Variable mode : length_mode.
  Local Notation p := (nested_program profile mode).
  Local Notation m := (nested_calls profile mode).
  Local Notation safe := (adequate (Λ:=stack_language p) NotStuck).

  (* The public callable and the outer caller are both valid
     entry points. Neither requires a private root for callable 5. *)
  Theorem nested_safe f xs w :
    Forall (live (integer_heap w)) (f :: xs) ->
    safe (Dispatching f xs []) (w,None)
      (λ r σ, σ.2 = pending r ∧ stack_graph_exit m integer_heap f xs w r σ.1).
  Proof.
    intros Hargs. apply (graph_stack_safe p m integer_heap resources integer_extra
      _ _ _ integer_reserve).
    - apply integer_closed.
    - constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; [by exists (global_plain [])|done].
    - by iIntros (γ) "H _ Hreserve"; iFrame.
    - intros Hinv γ δ.
      apply (link_block_stack nested_select (nested_runtime profile mode) (nested_bodies profile)
        7 γ integer_heap (integer_extra γ) δ).
      + apply nested_native.
      + intros t. by exists (global_plain []).
      + by iIntros (t) "$".
      + apply nested_ready.
  Qed.

  Theorem nested_caller_safe w :
    safe (Dispatching 10 [2] []) (w,None)
      (λ r σ, r = query_result w ∧ σ = (EchoInstalled,pending (query_result w)) ∧
        heap_closed (integer_heap σ.1) ∧
        Forall (live (integer_heap σ.1)) [exit_identity r;10;2]).
  Proof.
    eapply (exact_call_post p _ _ _ _ _ (λ r t, heap_closed (integer_heap t) ∧
      Forall (live (integer_heap t)) [exit_identity r;10;2])).
    - apply nested_result.
    - apply nested_safe. constructor; first by exists (global_plain [9;11]).
      constructor; [by exists global_receiver|done].
  Qed.

  Theorem nested_builtin_safe x w :
    live (integer_heap w) x ->
    safe (Dispatching 5 [x] []) (w,None)
      (λ r σ, r = nested_answer mode x w ∧
        σ = (nested_after mode x w,pending (nested_answer mode x w)) ∧
        heap_closed (integer_heap σ.1) ∧
        Forall (live (integer_heap σ.1)) [exit_identity r;5;x]).
  Proof.
    intros Hx.
    eapply (exact_call_post p _ _ _ _ _ (λ r t, heap_closed (integer_heap t) ∧
      Forall (live (integer_heap t)) [exit_identity r;5;x])).
    - apply nested_builtin_result.
    - apply nested_safe. constructor; last by constructor.
      by exists (global_plain [6]).
  Qed.

  Theorem nested_termination w out t :
    stack_terminates p (Dispatching 10 [2] []) (w,None) out t <->
      out = query_result w ∧ t = EchoInstalled.
  Proof. rewrite call_termination. exact (nested_result profile mode w out t). Qed.
End Safety.
