From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution
  NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns StackGraph
  StackProgram FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport
  NormalizeRuns NormalizeLink RelayBinding RelayTyping RelayResult.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Lemma relay_inputs w :
  Forall (live (binding_heap w)) (relay_captures ++ [10;3]).
Proof.
  apply Forall_app. split; first apply relay_captures_live.
  constructor; first by exists (global_plain [9;11]).
  constructor; [by exists (global_plain [4;11])|done].
Qed.

Lemma relay_call_spec `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}
    γ δ :
  ⊢ call_spec relay_calls (physical δ (graph_runtime binding_heap γ id (relay_extra γ)))
    (root γ) (stack_call relay_lowered δ).
Proof.
  apply (link_normalized_stack relay_dispatch binding_api relay_bodies 7 γ
    binding_heap (relay_extra γ) δ).
  - apply relay_native.
  - intros u. by exists (global_plain []).
  - by iIntros (u) "$".
  - apply relay_analyzed.
  - apply relay_ready.
Qed.

(* The registry independently roots the two captures. Identity 5 is
   absent from that reserve. Its lifetime across reentry relies on the
   references held by the caller and the native entry. *)
Theorem lowered_relay_safe w :
  adequate (Λ:=stack_language relay_lowered) NotStuck
    (Dispatching 10 [3] []) (w,None)
    (λ out σ, out = relay_answer w ∧ σ = (EchoInstalled,pending out) ∧
      heap_closed (binding_heap σ.1) ∧
      Forall (live (binding_heap σ.1)) [exit_identity out;10;3]).
Proof.
  have Hsafe : adequate (Λ:=stack_language relay_lowered) NotStuck
      (Dispatching 10 [3] []) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit relay_calls binding_heap 10 [3] w out σ.1).
  { apply (graph_stack_safe relay_lowered relay_calls binding_heap resources relay_extra
      _ _ _ relay_captures).
    - apply binding_closed.
    - apply relay_inputs.
    - by iIntros (γ) "H _ Hcap"; iFrame.
    - intros Hinv γ δ. apply relay_call_spec. }
  destruct Hsafe as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] r Hrun.
  destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
  apply (relay_effect w) in Hcall as [-> Hu]. simpl in Hu, He. by subst u err.
Qed.

Theorem lowered_relay_exact w out after :
  stack_terminates relay_lowered (Dispatching 10 [3] []) (w,None) out after <->
    out = relay_answer w ∧ after = EchoInstalled.
Proof.
  rewrite call_termination.
  rewrite (normalized_calls binding_api relay_bodies relay_dispatch
    (callbacks (reject_call 7)) relay_analyzed). apply relay_effect.
Qed.
