From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Lookup HookOverride RetainedHook
  Interop NativeExamples CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList HookOverride.
From SnakeEyes.Palladium Require Import Language ExpressionEffects ExpressionTransition ExpressionHook
  ExpressionHookOwnership StackWP StackRuns StackGraph StackCallbackGraph.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks MixedPrograms
  MixedRefinement MixedFrames MixedLink.

Local Open Scope nat_scope.

Definition mixed_Σ : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state (observed * state) nat)].

Section Safety.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable model : lookup_model hook_world nat unit.
  Local Notation p := (mixed_program ptr syms model).
  Local Notation m := (stack_semantics p).
  Variable answer : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hupdate : reader_update (Σ:=mixed_Σ) model answer final.

  (* The graph begins with separate roots for the callable, every
     argument occurrence and the displaced descriptor. The Iris
     proof constructs a new result root or a pending exception root. *)
  Theorem mixed_adequate f xs log σ :
    linked syms σ ->
    Forall (live (field_heap hook_start)) (f :: xs) ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs [])
      (((hook_start,log),σ),None) (λ r s, s.2 = pending r ∧
        stack_graph_exit m object_graph f xs ((hook_start,log),σ) r s.1).
  Proof.
    intros Htable Hinputs.
    apply (graph_stack_safe p m object_graph mixed_Σ (mixed_resources syms) f xs
      ((hook_start,log),σ) [4]).
    - apply hook_closed.
    - constructor; [by exists old_hook|done].
    - iIntros (γ) "Hfacts _ H4". iEval (rewrite /list_roots big_sepL_singleton) in "H4".
      iModIntro. iFrame. done.
    - intros Hinv γ δ. by apply (mixed_calls ptr syms model γ δ answer final).
  Qed.

  Definition exact_call fn x log σ expected ending kept :=
    adequate (Λ:=stack_language p) NotStuck (Dispatching 13 [fn;x] [])
      (((hook_start,log),σ),None) (λ r s, r = expected ∧ s.2 = pending r ∧
        s.1.1.1 = ending ∧ s.1.1.2 = kept ∧ restored syms σ s.1.2 ∧
        heap_closed (object_graph s.1) ∧
        Forall (live (object_graph s.1)) (exit_identity r :: 13 :: fn :: [x])).

  Theorem mixed_echo_safe x log σ :
    linked syms σ -> heap_state_invariant σ.(st_heap) ->
    live (field_heap hook_start) x ->
    exact_call 15 x log σ (Returned x) hook_start (x :: log).
  Proof.
    intros Htable Hv Hx.
    destruct (mixed_adequate 13 [15;x] log σ Htable) as [Hdone Hsafe].
    { constructor; [by exists hook_object|]. constructor; [by exists hook_object|by constructor]. }
    constructor; last exact Hsafe.
    intros rest [[[u next] τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hclosed & Hlive).
    apply (call_termination p) in Hcall.
    apply (mixed_echo ptr syms model hook_start log σ x r u next τ Htable)
      in Hcall as [-> [-> [-> Hframe]]].
    split; first done. split; first done. split; first done. split; first done.
    split; last done. by eapply frame_restored.
  Qed.

  Theorem mixed_relay_safe log σ :
    linked syms σ -> heap_state_invariant σ.(st_heap) ->
    exact_call 10 11 log σ (name_exception (λ _ : unit,7) answer) final log.
  Proof.
    intros Htable Hv.
    destruct (mixed_adequate 13 [10;11] log σ Htable) as [Hdone Hsafe].
    { repeat constructor; by exists hook_object. }
    constructor; last exact Hsafe.
    intros rest [[[u next] τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hclosed & Hlive).
    apply (call_termination p) in Hcall.
    apply (mixed_relay_exit ptr syms model log σ answer final Htable (proj1 Hupdate))
      in Hcall as [-> [-> [-> Hframe]]].
    split; first done. split; first done. split; first done. split; first done.
    split; last done. by eapply frame_restored.
  Qed.
End Safety.

(* Existence of a completed execution and safety of every execution
   are separate claims because Caesium permits stack allocation failure. *)
Definition verified model fn x r u kept :=
  executes model fn x r u kept ∧
  exact_call handles symbols_here model fn x [] initial_c r u kept.

Example echo_verified :
  verified (retained_lookup plain_hooks) 15 11 (Returned 11) hook_start [11].
Proof.
  split; first apply python_echo.
  apply (mixed_echo_safe _ _ _ _ _ reader_success _ _ _ methods_linked initial_c_valid).
  by exists hook_object.
Qed.

Example reentry_verified :
  verified (retained_lookup plain_hooks) 10 11 (Returned 6) retained_success [].
Proof.
  split; first apply python_reentry.
  exact (mixed_relay_safe _ _ _ _ _ reader_success _ _ methods_linked initial_c_valid).
Qed.

Example reentry_error_verified :
  verified (retained_lookup propagate_base) 10 11 (Raised 7) retained_error [].
Proof.
  split; first apply python_reentry_error.
  exact (mixed_relay_safe _ _ _ _ _ reader_failure _ _ methods_linked initial_c_valid).
Qed.
