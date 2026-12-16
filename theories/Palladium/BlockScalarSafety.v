From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph StackRuns
  ForcedCalls BlockProgram SavedGlobalModel BoxedModel BoxedHeap BoxedProgram BoxedSupport
  BlockScalar BlockScalarRuns BlockScalarOwnership.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Section Runs.
  Variable strategy : length_strategy.
  Variable mode : length_mode.
  Local Notation p := (length_program strategy mode).
  Local Notation m := (length_semantics strategy mode).
  Local Notation start := (Dispatching 10 length_args []).

  Lemma length_block_safe w :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m integer_heap 10 length_args w out σ.1).
  Proof.
    apply (graph_stack_safe p m integer_heap resources integer_extra _ _ _ integer_reserve).
    - apply integer_closed.
    - constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain [9;11]).
      constructor; first by exists (global_plain [4;11]).
      constructor; [by exists global_receiver|done].
    - by iIntros (γ) "H _ Hreserve"; iFrame.
    - intros Hinv γ δ.
      apply (link_block_stack length_select (boxed_api mode) (length_blocks strategy)
        7 γ integer_heap (integer_extra γ) δ).
      + intros f xs t key. unfold length_select. repeat case_bool_decide; done.
      + intros t. by exists (global_plain []).
      + by iIntros (t) "$".
      + apply length_block_ready.
  Qed.

  Theorem length_block_verified w :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ out σ, out = snapshot_answer strategy mode w ∧
        σ = (snapshot_world strategy mode w,pending (snapshot_answer strategy mode w)) ∧
        heap_closed (integer_heap σ.1) ∧
        Forall (live (integer_heap σ.1)) (exit_identity out :: 10 :: length_args)).
  Proof.
    eapply (exact_call_post p _ _ _ _ _ (λ r after, heap_closed (integer_heap after) ∧
      Forall (live (integer_heap after)) (exit_identity r :: 10 :: length_args))).
    - apply length_block_effect.
    - apply length_block_safe.
  Qed.

  Theorem length_block_termination w r after :
    stack_terminates p start (w,None) r after <->
      r = snapshot_answer strategy mode w ∧ after = snapshot_world strategy mode w.
  Proof. rewrite call_termination. exact (length_block_effect strategy mode w r after). Qed.
End Runs.

(* Same initial scalar 300. Delaying the constructor until after
   switch preserves its mutation on allocation failure. Reading a
   new length after the switch obtains 7 and its cached object. *)
Example saved_is_not_fresh :
  stack_terminates (length_program BoxSaved CacheHit) (Dispatching 10 length_args [])
    (PickInstalled,None) (Raised 19) EchoInstalled ∧
  stack_terminates (length_program BoxFresh CacheHit) (Dispatching 10 length_args [])
    (PickInstalled,None) (Returned 17) EchoInstalled ∧
  stack_terminates (length_program BoxFirst CacheHit) (Dispatching 10 length_args [])
    (PickInstalled,None) (Raised 19) PickInstalled.
Proof. by rewrite !length_block_termination. Qed.

Example early_failure_suppresses_callback mode :
  stack_terminates (length_program BoxFirst mode) (Dispatching 10 length_args [])
    (PickAndRaise,None) (Raised 19) PickAndRaise ∧
  stack_terminates (length_program BoxSaved mode) (Dispatching 10 length_args [])
    (PickAndRaise,None) (Raised 7) EchoInstalled ∧
  stack_terminates (length_program BoxFresh mode) (Dispatching 10 length_args [])
    (PickAndRaise,None) (Raised 7) EchoInstalled.
Proof. rewrite !length_block_termination. by destruct mode. Qed.

Example fresh_measure_can_raise :
  stack_terminates (length_program BoxFresh BadSize) (Dispatching 10 length_args [])
    (PickInstalled,None) (Raised 18) EchoInstalled ∧
  stack_terminates (length_program BoxSaved BadSize) (Dispatching 10 length_args [])
    (PickInstalled,None) (Raised 19) EchoInstalled.
Proof. by rewrite !length_block_termination. Qed.
