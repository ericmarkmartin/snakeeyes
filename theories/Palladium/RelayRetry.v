From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop CallStack
  CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackRuns
  StackProgram FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport
  NormalizeRuns NormalizeLink RelayBinding RelayTyping RelayResult RelaySafety
  SequentialRetry RetryStackRuns RetryGraph RelayCleanup.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation start := (Dispatching 10 [3] []).
Local Notation inner := (stack_sequence relay_lowered).
Local Notation changed := (binding_heap EchoInstalled).

(* The handler reruns outer(thunk), including resolution of the
   global. The cleanup contract may admit several successor worlds. *)
Theorem relay_retry_safe (release : relay_cleanup) w :
  (∀ e v, ∃ u, release e v u) ->
  adequate (Λ:=retry_language inner start release) NotStuck (start_retry inner start) (w,None)
    (λ out σ, retry_choices release w out ∧ σ = (EchoInstalled,pending out) ∧
      heap_closed changed ∧ Forall (live changed) [exit_identity out;10;3]).
Proof.
  intros Hen.
  destruct (retry_graph_safe relay_lowered relay_calls release binding_heap resources
    relay_extra _ _ _ relay_captures (binding_closed w) (relay_inputs w)
    ltac:(by iIntros (γ) "H _ Hcap"; iFrame)
    (λ γ, relay_release γ release Hen) ltac:(intros Hinv γ δ; apply relay_call_spec)) as [Hdone Hsteps].
  constructor; last done. intros rest [u err] r Hrun.
  destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
  apply (relay_retry_effect _ relay_effect) in Hcall as [Hchoices Hu].
  cbn [fst snd] in Hu, He. by subst u err.
Qed.

Lemma generated_relay_effect w :
  effect_at (call (stack_semantics relay_lowered) 10 [3]) w (relay_answer w) EchoInstalled.
Proof.
  intros out after. rewrite (normalized_calls binding_api relay_bodies relay_dispatch
    (callbacks (reject_call 7)) relay_analyzed). apply relay_effect.
Qed.

Theorem relay_retry_exact release w out after :
  retried_stack relay_lowered 10 [3] release w out after <->
    retry_choices release w out ∧ after = EchoInstalled.
Proof.
  rewrite retried_stack_exact. by apply relay_retry_effect, generated_relay_effect.
Qed.

(* A single permitted relation can expose all three outcomes. None
   represents a third invocation, even when the second attempt raises. *)
Definition arbitrary_cleanup : relay_cleanup := λ _ _ _, True.

Theorem possible_after_error r :
  retried_stack relay_lowered 10 [3] arbitrary_cleanup PickAndRaise r EchoInstalled <->
    r = Returned 2 ∨ r = Returned 3 ∨ r = Raised 7.
Proof.
  rewrite relay_retry_exact. split.
  - intros [([| |] & _ & ->) _]; cbn [relay_answer]; auto.
  - intros [->|[->| ->]]; split; try done.
    + by exists PickInstalled.
    + by exists EchoInstalled.
    + by exists PickAndRaise.
Qed.
