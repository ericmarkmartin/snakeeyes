From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects RetryOnce Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP
  SavedGlobalModel SavedGlobalGraph SavedGlobalSupport FrameTrace SavedGlobalProgram
  RelayBinding RelayTyping RelayResult RelaySafety RelayCleanup
  SequentialRetry RetryProjection RetryStackRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds RetryBounds
  MixedPrograms NestedSafety NormalizedSafety RelayHistory NormalizedRelay.

Local Open Scope nat_scope.

Definition final_binding w fresh :=
  match w with PickAndRaise => fresh | _ => w end.

(* The release step is an abstract runtime service. It assigns the
   public binding and preserves the private increment log and C state. *)
Definition reset_binding fresh :=
  extend_release (S:=state) (extend_release (S:=list nat) (assign_target fresh)).

Section Retry.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable fresh : binding_state.
  Local Notation p := (compiled_relay ptr syms).
  Local Notation m := (stack_semantics (relay_methods ptr syms)).
  Local Notation inner := (stack_sequence p).
  Local Notation start := (Dispatching 10 [3] []).
  Local Notation changed := (binding_heap EchoInstalled).
  Local Notation attempt := (call m 10 [3]).
  Local Notation cleanup := (reset_binding fresh).
  Local Notation choice w := (final_binding w fresh).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((binding_state * list nat) * state) nat)].

  Lemma recovery_history w log :
    call_bound syms (retry_once attempt cleanup) (w,log) (active_frames (choice w))
      (relay_answer (choice w)) (EchoInstalled,final_log (choice w) log).
  Proof.
    destruct w.
    - apply bound_first_return. exact (relay_history ptr syms PickInstalled log).
    - change (call_bound syms (retry_once attempt cleanup) (PickAndRaise,log)
        (active_frames fresh) (relay_answer fresh) (EchoInstalled,final_log fresh log)).
      replace (active_frames fresh) with (Nat.max 1 (active_frames fresh)) by (destruct fresh; done).
      eapply bound_after_cleanup with (fresh := (fresh,log)).
      + exact (relay_history ptr syms PickAndRaise log).
      + intros σ [[u next] τ]. change
          (((u = fresh ∧ next = log) ∧ τ = σ) <-> ((u,next),τ) = ((fresh,log),σ)).
        naive_solver.
      + apply relay_history.
    - apply bound_first_return. exact (relay_history ptr syms EchoInstalled log).
  Qed.

  Theorem recovery_safe w log σ :
    linked syms σ ->
    adequate (Λ:=retry_language inner start cleanup) NotStuck
      (start_retry inner start) (((w,log),σ),None)
      (λ r s, r = relay_answer (choice w) ∧ s.2 = pending r ∧
        s.1.1 = (EchoInstalled,final_log (choice w) log) ∧ preserved σ s.1.2 ∧
        heap_closed changed ∧ Forall (live changed) [exit_identity r;10;3]).
  Proof.
    intros Hlink.
    destruct (normalized_handler relay_dispatch binding_api relay_bodies 7 ptr syms
      record_increment binding_heap relay_native (λ _ _, eq_refl)
      ltac:(intros v; by exists (global_plain [])) relay_analyzed Σ relay_extra
      ltac:(by iIntros (γ v) "$") relay_ready (assign_target fresh)
      10 [3] w relay_captures log σ (binding_closed w) (relay_inputs w)
      ltac:(by iIntros (γ) "Hfacts _ Hrefs"; iFrame)
      (λ γ, relay_release (Σ:=Σ) γ (assign_target fresh) ltac:(intros e v; by exists fresh))
      Hlink) as [Hdone Hsteps].
    constructor; last done.
    intros rest [[u τ] err] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & _ & Hcall & _ & Hheap & Hlive).
    destruct (proj1 (recovery_history w log σ Hlink) _ _ _ Hcall) as [-> [-> Hstable]].
    done.
  Qed.

  Theorem recovery_returns w log σ :
    linked syms σ -> capacity σ (active_frames (choice w)) ->
    ∃ τ, retried_stack p 10 [3] cleanup ((w,log),σ) (relay_answer (choice w))
      ((EchoInstalled,final_log (choice w) log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom.
    destruct (proj2 (recovery_history w log σ Hlink) Hroom) as (τ & Hrun & Hp).
    exists τ. split; last done.
    by apply (normalized_retry_execution relay_dispatch binding_api relay_bodies 7 ptr syms
      record_increment relay_analyzed (assign_target fresh)).
  Qed.
End Retry.

(* An initial raising descriptor forces recovery. Echo returns the
   thunk without reentry, Relay may return the receiver or raise again. *)
Theorem recovery_verified fresh :
  let p := compiled_relay handles symbols_here in
  let start := Dispatching 10 [3] [] in
  let changed := binding_heap EchoInstalled in
  let inner := stack_sequence p in
  let cleanup := reset_binding fresh in
  (∃ τ, retried_stack p 10 [3] cleanup ((PickAndRaise,[]),initial_c) (relay_answer fresh)
    ((EchoInstalled,final_log fresh []),τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=retry_language inner start cleanup) NotStuck
    (start_retry inner start) (((PickAndRaise,[]),initial_c),None)
    (λ r s, r = relay_answer fresh ∧ s.2 = pending r ∧
      s.1.1 = (EchoInstalled,final_log fresh []) ∧ preserved initial_c s.1.2 ∧
      heap_closed changed ∧ Forall (live changed) [exit_identity r;10;3]).
Proof.
  split.
  - apply (recovery_returns _ _ fresh PickAndRaise _ _ methods_linked), empty_capacity.
    by destruct fresh; vm_compute.
  - by apply (recovery_safe _ _ fresh PickAndRaise), methods_linked.
Qed.
