From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Interop NativeExamples
  Participants CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep ExpressionProduct ExpressionTransition
  FrameControl StackWP StackProgram PrivateExample SavedGlobalModel SavedGlobalGraph
  SavedGlobalSupport FrameTrace SavedGlobalProgram RelayBinding RelayTyping RelayResult
  SequentialRuns HandlerControl HandlerRuns HandlerAssets HandlerSafety RelayHandler RelayHandleSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackBounds CallbackProjection
  MixedPrograms NestedSafety RelayHistory NormalizedRelay HandlerBounds NormalizedHandler.

Local Open Scope nat_scope.

Definition rescue_log w k (log : list nat) :=
  match w with
  | PickAndRaise => match k with CallCaught => log | _ => 7 :: log end
  | _ => final_log w log
  end.

Section Execution.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation lifted := (extended_api (Aux:=list nat) binding_api).
  Local Notation fail := (reject_call (W:=binding_state) 7).
  Local Notation fallback := (extended_fallback (Aux:=list nat) fail).
  Local Notation choose := (method_select (Aux:=list nat) relay_dispatch).
  Local Notation python := (frame_participant lifted relay_bodies).
  Local Notation native := (methods ptr syms record_increment fallback).
  Local Notation m := (stack_semantics (relay_methods ptr syms)).
  Local Notation p := (λ _ : handler_stack nat, compiled_relay ptr syms).
  Local Notation inner := (scope_program p).
  Local Notation start s := (run_scope inner s None (Dispatching 10 [3] [])).
  Local Notation seq s k := (handler_sequence inner s (callback_start (handler_id k))).
  Local Notation changed := (binding_heap EchoInstalled).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state ((binding_state * list nat) * state) nat);
      handlersΣ nat].

  Lemma caught_history k log :
    call_bound syms (call m (handler_id k) [7]) (EchoInstalled,log) 1 (handler_answer k)
      (EchoInstalled,rescue_log PickAndRaise k log).
  Proof.
    have Hecho : call_bound syms (call m 8 [7]) (EchoInstalled,log) 1
        (Returned 7) (EchoInstalled,7 :: log).
    { by apply (bound_echo choose python ptr syms record_increment fallback). }
    destruct k; first exact Hecho.
    - apply (bound_relay choose python ptr syms record_increment fallback); first done.
      apply bound_local. intros σ r [[u next] τ].
      rewrite (call_selected m 7 [] ((EchoInstalled,log),σ) OtherEntry eq_refl)
        (unavailable_run choose python ptr (method_entry ptr syms)
          (method_import ptr syms record_increment) fallback).
      change ((((r = Raised 7 ∧ u = EchoInstalled) ∧ next = log) ∧ τ = σ) <->
        r = Raised 7 ∧ ((u,next),τ) = ((EchoInstalled,log),σ)). naive_solver.
    - apply (bound_redirect _ _ (call m 8 [7]) _ (EchoInstalled,log)); last exact Hecho.
      intros σ. exact (resolved_relay choose lifted native 7 ((EchoInstalled,log),σ)
        8 ((EchoInstalled,log),σ) eq_refl (extend_effect_at _ _ _ _ σ
          (extend_effect_at _ _ _ _ log (target_at EchoInstalled)))).
  Qed.

  (* A failed descriptor cannot reach the captured Echo. The only
     increment in its successful rescue path belongs to the handler. *)
  Lemma rescue_history s w k log :
    call_bound syms (handled_call (λ _,m) s 10 [3] (handler_id k)) (w,log)
      (active_frames w) (rescue_result w k) (EchoInstalled,rescue_log w k log).
  Proof.
    destruct w.
    - apply bound_no_catch. exact (relay_history ptr syms PickInstalled log).
    - eapply bound_after_catch with (n := 1) (k := 1).
      + exact (relay_history ptr syms PickAndRaise log).
      + apply caught_history.
    - apply bound_no_catch. exact (relay_history ptr syms EchoInstalled log).
  Qed.

  Theorem rescue_safe s w k log σ :
    Forall (live (binding_heap w)) (handled_ids s) -> linked syms σ ->
    adequate (Λ:=sequential_language (seq s k)) NotStuck (start s) (((w,log),σ),None)
      (λ r t, r = (s,rescue_result w k) ∧ t.2 = pending r.2 ∧
        t.1.1 = (EchoInstalled,rescue_log w k log) ∧ preserved σ t.1.2 ∧
        heap_closed changed ∧ Forall (live changed)
          (exit_identity r.2 :: handler_inputs s 10 [3] (handler_id k))).
  Proof.
    intros Hlive Hlink.
    destruct (normalized_catch_safe relay_dispatch binding_api relay_bodies 7 ptr syms
      record_increment relay_native (λ _ _, eq_refl) relay_analyzed binding_heap
      ltac:(intros v; by exists (global_plain [])) Σ relay_extra
      ltac:(by iIntros (γ v) "$") relay_ready s 10 [3] (handler_id k) w relay_captures log σ
      (binding_closed w) (rescue_inputs s k w Hlive)
      ltac:(by iIntros (γ) "Hfacts _ Hrefs"; iFrame)
      ltac:(by iIntros (γ u e) "$") Hlink) as [Hdone Hsteps].
    constructor; last done.
    intros rest [[u τ] err] [t r] Hrun.
    destruct (Hdone rest _ _ Hrun) as (Ht & He & _ & Hcall & _ & Hheap & Hinputs).
    destruct (proj1 (rescue_history s w k log σ Hlink) _ _ _ Hcall) as [Hr [Hu Hp]].
    cbn [fst snd] in Ht, Hr. by subst t r u.
  Qed.

  Theorem rescue_returns s w k log σ :
    linked syms σ -> capacity σ (active_frames w) ->
    ∃ τ, preserved σ τ ∧ ∃ n, completes_in (seq s k) n (start s) (((w,log),σ),None)
      (s,rescue_result w k) (((EchoInstalled,rescue_log w k log),τ),pending (rescue_result w k)).
  Proof.
    intros Hlink Hroom.
    destruct (proj2 (rescue_history s w k log σ Hlink) Hroom) as (τ & Hrun & Hp).
    exists τ. split; first done.
    by apply (normalized_catch_execution relay_dispatch binding_api relay_bodies 7 ptr syms
      record_increment relay_analyzed).
  Qed.
End Execution.

Theorem rescue_verified k :
  let p := λ _ : handler_stack nat, compiled_relay handles symbols_here in
  let inner := scope_program p in
  let start := run_scope inner prior_scope None (Dispatching 10 [3] []) in
  let seq := handler_sequence inner prior_scope (callback_start (handler_id k)) in
  let before := (((PickAndRaise,[]),initial_c),None) in
  let answer := handler_answer k in
  let final := (EchoInstalled,rescue_log PickAndRaise k []) in
  let changed := binding_heap EchoInstalled in
  (∃ τ, preserved initial_c τ ∧ ∃ n, completes_in seq n start before
    (prior_scope,answer) ((final,τ),pending answer)) ∧
  adequate (Λ:=sequential_language seq) NotStuck start before
    (λ r t, r = (prior_scope,answer) ∧ t.2 = pending r.2 ∧
      t.1.1 = final ∧ preserved initial_c t.1.2 ∧ heap_closed changed ∧
      Forall (live changed) [exit_identity r.2;10;handler_id k;3;7;7]).
Proof.
  split.
  - apply (rescue_returns _ _ prior_scope PickAndRaise _ _ _ methods_linked), empty_capacity.
    by vm_compute.
  - by apply (rescue_safe _ _ prior_scope PickAndRaise); [apply prior_live|apply methods_linked].
Qed.
