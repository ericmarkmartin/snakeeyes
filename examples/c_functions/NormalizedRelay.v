From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackRuns StackGraph
  StackProgram SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport FrameTrace
  RelayBinding RelayTyping RelayResult RelaySafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  NormalizedCallbacks NormalizedSafety RelayHistory.

Local Open Scope nat_scope.

Section Example.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Definition compiled_relay := normalized_methods relay_dispatch binding_api relay_bodies
    7 ptr syms record_increment.
  Local Notation p := compiled_relay.
  Local Notation start := (Dispatching 10 [3] []).
  Local Notation changed := (binding_heap EchoInstalled).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((binding_state * list nat) * state) nat)].

  (* Project only the public operation proofs. The generated-method
     result still tracks the exact private increment history. *)
  Theorem compiled_relay_safe w log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (((w,log),σ),None)
      (λ r s, r = relay_answer w ∧ s.2 = pending r ∧
        s.1.1 = (EchoInstalled,final_log w log) ∧ preserved σ s.1.2 ∧
        heap_closed changed ∧ Forall (live changed) [exit_identity r;10;3]).
  Proof.
    intros Hlink.
    destruct (normalized_adequate relay_dispatch binding_api relay_bodies 7 ptr syms
      record_increment binding_heap relay_native (λ _ _, eq_refl)
      ltac:(intros v; by exists (global_plain [])) relay_analyzed Σ relay_extra
      ltac:(by iIntros (γ v) "$") relay_ready
      10 [3] w relay_captures log σ (binding_closed w) (relay_inputs w)
      ltac:(by iIntros (γ) "Hfacts _ Hrefs"; iFrame) Hlink) as [Hdone Hsteps].
    constructor; last done.
    intros rest [[u τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hstable & Hcall & _ & Hheap & Hlive).
    destruct (proj1 (relay_history ptr syms w log σ Hlink)
      _ _ _ Hcall) as [-> [-> _]]. done.
  Qed.

  Theorem compiled_relay_returns w log σ :
    linked syms σ -> capacity σ (active_frames w) ->
    ∃ τ, stack_terminates p start (((w,log),σ),None)
      (relay_answer w) ((EchoInstalled,final_log w log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (relay_history ptr syms w log σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. split; last done. apply call_termination.
    by apply (normalized_methods_agree relay_dispatch binding_api relay_bodies 7
      ptr syms record_increment relay_analyzed).
  Qed.
End Example.

(* A concrete witness for each of the three possible initial bindings. *)
Theorem compiled_relay_verified w :
  let p := compiled_relay handles symbols_here in
  let start := Dispatching 10 [3] [] in
  let changed := binding_heap EchoInstalled in
  (∃ τ, stack_terminates p start (((w,[]),initial_c),None)
    (relay_answer w) ((EchoInstalled,final_log w []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start (((w,[]),initial_c),None)
    (λ r s, r = relay_answer w ∧ s.2 = pending r ∧
      s.1.1 = (EchoInstalled,final_log w []) ∧ preserved initial_c s.1.2 ∧
      heap_closed changed ∧ Forall (live changed) [exit_identity r;10;3]).
Proof.
  split.
  - apply (compiled_relay_returns _ _ _ _ _ methods_linked), empty_capacity.
    by destruct w; vm_compute.
  - by apply compiled_relay_safe, methods_linked.
Qed.
