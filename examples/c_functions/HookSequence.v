From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Lockstep StackWP SequentialWP
  PublicBinding DescriptorContract DispatchFollow FollowGraph GetterHeap
  HookStackGraph HookStackProgram HookStackTyping HookStackSafety HookFollow
  HookFollowClient HookFollowSafety.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph ServiceLink GetterHistory HookCallbacks HookHistory HookPhases.

Local Open Scope nat_scope.
Local Notation world := (hook_memory (list nat)).

Section Program.
  Variable accept : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_hooks accept ptr syms log_hold).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) hooked_heap).
  Local Notation extra γ := (method_resources (Aux:=list nat) syms (hook_extra γ)).
  Local Notation machine := (use_stack p 22 2).
  Local Notation start c := (use_start p 22 2 (query_input c)).

  (* Reuse the public client proof under the generated binding with
     no assumptions about its private memory at the client level. *)
  Theorem private_query_wp
      `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state world nat)} γ δ c abort :
    let visible := hook_runtime (Aux:=list nat) syms γ δ in
    root γ 2 -∗ root γ (query_input c) -∗
    registered_state visible (root γ) 22 (Installed abort,0) None -∗
    sequential_wp machine δ (start c) (query_post accept visible (root γ) c abort).
  Proof.
    intros visible. iApply (wp_queries p m δ erase (installed syms)
      (graph_runtime graph γ id (extra γ)) (root γ) accept c abort).
    - exact (service_projection hook_dispatch (hooked_host accept) (hook_host _ accept)
        31 ptr syms log_hold hook_unary (λ _ _, eq_refl) (hook_layers accept)).
    - by iApply hook_callbacks.
  Qed.

  Variable c : query_case.
  Variable abort : bool.
  Variable log : list nat.
  Local Notation initial := ((Installed abort,0),log).
  Local Notation pair := (query_out c accept abort).
  Local Notation history := (observed pair.1 log).
  Local Notation middle := (query_mid c accept abort).
  Local Notation after := (query_state c accept abort).
  Local Notation final := (after,history).
  Local Notation op := (λ x k, call m 22 [x;k]).
  Local Notation use := (use_action op 2 (query_input c)).

  Lemma query_trace σ :
    linked syms σ ->
    (∀ r v τ, use (initial,σ) r (v,τ) ->
      r = pair ∧ v = final ∧ preserved σ τ ∧ (room pair.1 = 0 -> τ = σ)) ∧
    (capacity σ (room pair.1) -> ∃ τ, use (initial,σ) pair (final,τ) ∧ preserved σ τ).
  Proof.
    apply (trace_saved syms op 2 (query_input c) initial (middle,history) final
      (room pair.1) pair (first_phase accept ptr syms c abort log)).
    have H := next_phase accept ptr syms c abort history.
    destruct pair as [[y|] r]; first done.
    destruct r; first done. cbn in H. by rewrite H.
  Qed.

  Definition full_query_post σ (r : option nat * api_result nat nat) (s : world * option nat) :=
    s.2 = pending r.2 ∧ query_exit c accept abort r s.1.1.1 ∧
    s.1.1.2 = observed r.1 log ∧ preserved σ s.1.2 ∧ (r.1 = None -> s.1.2 = σ).

  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Theorem safe_query σ :
    linked syms σ ->
    adequate (Λ:=sequential_language machine) NotStuck (start c) ((initial,σ),None)
      (full_query_post σ).
  Proof.
    intros Hlink.
    have H : adequate (Λ:=sequential_language machine) NotStuck (start c) ((initial,σ),None)
        (λ r s, s.2 = pending r.2 ∧ use (initial,σ) r s.1 ∧ heap_closed (graph s.1) ∧
          Forall (live (graph s.1)) (query_roots c r)).
    { apply (follow_graph_safe p m graph 22 2 (query_input c) (initial,σ) Σ (λ γ, extra γ) []).
      - apply hooked_closed.
      - apply query_live.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. by apply hook_callbacks. }
    destruct H as [Hdone Hsafe]. constructor; last done.
    intros rest [[v τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hrel & Hheap & Hlive).
    destruct (proj1 (query_trace σ Hlink) _ _ _ Hrel) as [-> [-> [Hp Hsame]]].
    split; first done. split.
    - do 4 (split; first done). by apply after_sweep.
    - split; first done. split; first done. intros Hnone. apply Hsame. by rewrite Hnone.
  Qed.

  Theorem finish_query σ :
    linked syms σ -> capacity σ (room pair.1) ->
    ∃ τ, use_terminates p 22 2 (query_input c) (initial,σ) pair (final,τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (query_trace σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. by rewrite use_exact.
  Qed.
End Program.

(* A single state, including the native allocation history, is used
   through both dispatches. The only native retain is on the saved
   first result. If the first invocation raises, no retain occurs. *)
Theorem compiled_query_verified c accept abort :
  let p := compiled_hooks accept handles symbols_here log_hold in
  let start := use_start p 22 2 (query_input c) in
  let initial := (((Installed abort,0),[]),initial_c) in
  let pair := query_out c accept abort in
  let final := (query_state c accept abort,observed pair.1 []) in
  (∃ τ, use_terminates p 22 2 (query_input c) initial pair (final,τ) ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (use_stack p 22 2)) NotStuck start (initial,None)
    (full_query_post accept c abort [] initial_c).
Proof.
  split.
  - apply (finish_query _ _ _ _ _ _ _ methods_linked), empty_capacity.
    by destruct (query_out c accept abort).1; vm_compute.
  - by apply safe_query, methods_linked.
Qed.
