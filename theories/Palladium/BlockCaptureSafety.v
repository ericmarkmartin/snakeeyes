From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph StackRuns
  ForcedCalls BlockProgram SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport
  BlockCapture BlockCaptureRuns BlockCaptureOwnership.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Section Runs.
  Variable refresh : bool.
  Local Notation p := (capture_program refresh).
  Local Notation m := (capture_calls refresh).
  Local Notation start := (Dispatching 10 outer_args []).

  (* Picker 5 loses its only incoming graph edge in the callback.
     Its liveness comes from the local stored before that call. *)
  Theorem capture_safe w :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m binding_heap 10 outer_args w out σ.1).
  Proof.
    apply (graph_stack_safe p m binding_heap resources global_extra _ _ _ []).
    - apply binding_closed.
    - constructor; first by exists (global_plain [9;11]).
      constructor; first by exists (global_plain [4;11]).
      constructor; first by exists global_receiver.
      constructor; [by exists (global_plain [])|constructor].
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ.
      apply (link_block_stack global_dispatch binding_api (capture_blocks refresh) 7 γ
        binding_heap (global_extra γ) δ).
      + apply global_native.
      + intros t. by exists (global_plain []).
      + by iIntros (t) "$".
      + apply capture_ready.
  Qed.

  Theorem capture_verified w :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ out σ, out = capture_answer refresh w ∧
        σ = (EchoInstalled,pending (capture_answer refresh w)) ∧ heap_closed (binding_heap σ.1) ∧
        Forall (live (binding_heap σ.1)) (exit_identity out :: 10 :: outer_args)).
  Proof.
    eapply (exact_call_post p _ _ _ _ _ (λ r after, heap_closed (binding_heap after) ∧
      Forall (live (binding_heap after)) (exit_identity r :: 10 :: outer_args))).
    - apply capture_effect.
    - apply capture_safe.
  Qed.

  Theorem capture_termination w r after :
    stack_terminates p start (w,None) r after <->
      r = capture_answer refresh w ∧ after = EchoInstalled.
  Proof. rewrite call_termination. exact (capture_effect refresh w r after). Qed.
End Runs.
