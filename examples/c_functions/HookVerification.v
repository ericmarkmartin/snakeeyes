From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Tracing Result Effects Attributes
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph GetterHeap GetterOutcome HookStackGraph HookStackOutcome HookStackSafety
  HookStackTyping.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph TraceBounds GetterHistory HookCallbacks HookHistory.

Local Open Scope nat_scope.
Local Notation world := (hook_memory (list nat)).
Local Notation start fn xs := (Dispatching fn xs []).

Definition final_hook_read fn xs seen out u log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := hooked_heap s.1.1.1 in
  let refs := exit_identity r :: fn :: xs in
  r = out ∧ s.2 = pending r ∧ s.1.1 = (u,observed seen log) ∧
  preserved σ s.1.2 ∧ (seen = None -> s.1.2 = σ) ∧
  heap_closed heap ∧ Forall (live heap) refs ∧
  retired_edges s.1.1.1 (list_to_set_disj refs).

Section Concrete.
  Variable accept : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_hooks accept ptr syms log_hold).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) hooked_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Theorem compiled_hooks_safe fn xs w log σ seen out u :
    linked syms σ ->
    Forall (live (hooked_heap w)) (fn :: xs) ->
    trace_bound syms (call m fn xs) (w,log) (room seen) out (u,observed seen log) ->
    adequate (Λ:=stack_language p) NotStuck (start fn xs) (((w,log),σ),None)
      (final_hook_read fn xs seen out u log σ).
  Proof.
    intros Hlink Hinput [Hbound Hlocal].
    have H : adequate (Λ:=stack_language p) NotStuck (start fn xs) (((w,log),σ),None)
        (λ r s, s.2 = pending r ∧ stack_graph_exit m graph fn xs ((w,log),σ) r s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (hook_extra γ))
        _ _ _ []).
      - apply hooked_closed.
      - exact Hinput.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ δ. by apply hook_callbacks. }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    destruct (proj1 (Hbound σ Hlink) _ _ _ Hcall) as [-> [-> Hp]].
    have Hsame : seen = None -> τ = σ.
    { intros ->. apply (Hlocal eq_refl σ) in Hcall as [_ [= Hsame]]. done. }
    unfold final_hook_read. cbn [fst snd]. do 7 (split; first done). by apply after_sweep.
  Qed.
End Concrete.

Section Installed.
  Variable accept : bool.
  Local Notation p := (compiled_hooks accept handles symbols_here log_hold).
  Local Notation m := (stack_semantics p).
  Local Notation initial w := (((w,[]),initial_c),None).

  Definition completed_hook fn xs w seen out u :=
    (∃ τ, stack_terminates p (start fn xs) (initial w) out ((u,observed seen []),τ) ∧
      preserved initial_c τ) ∧
    adequate (Λ:=stack_language p) NotStuck (start fn xs) (initial w)
      (final_hook_read fn xs seen out u [] initial_c).

  Theorem compiled_hooks_verified fn xs w seen out u :
    Forall (live (hooked_heap w)) (fn :: xs) ->
    trace_bound symbols_here (call m fn xs) (w,[]) (room seen) out (u,observed seen []) ->
    completed_hook fn xs w seen out u.
  Proof.
    intros Hlive Htrace. split.
    - destruct (proj2 (proj1 Htrace initial_c methods_linked)
        (empty_capacity (room seen) ltac:(by destruct seen; vm_compute))) as (τ & Hrun & Hp).
      exists τ. by rewrite call_termination.
    - by apply compiled_hooks_safe; first apply methods_linked.
  Qed.

  Theorem compiled_hook_reader again w :
    completed_hook (reader again) [2] w (field_kept accept w)
      (field_reply accept again w) (field_after accept w).
  Proof.
    apply compiled_hooks_verified; [by apply check_roots_exact; destruct again|apply reader_history].
  Qed.

  Theorem compiled_hook_missing w :
    completed_hook 22 [2;12] w (backup_kept w 12) (backup_reply w 12) (after_hook_clear w).
  Proof. apply compiled_hooks_verified; [by apply check_roots_exact|apply absent_history]. Qed.

  Theorem compiled_hook_alias w : completed_hook 22 [2;2] w None (Raised 31) w.
  Proof. apply compiled_hooks_verified; [by apply check_roots_exact|apply alias_history]. Qed.
End Installed.

(* Each read yields the same instance value after both successful
   paths, yet the native increment was on different identities. *)
Example echo_paths :
  completed_hook true 24 [2] (Installed false,0) (Some 14) (Returned 13) (Replaced,0) ∧
  completed_hook true 24 [2] (Installed true,0) (Some 6) (Returned 13) (Replaced,1) ∧
  completed_hook false 24 [2] (Installed true,0) None (Raised 7) (Replaced,0).
Proof.
  split; first exact (compiled_hook_reader true true (Installed false,0)).
  split; [exact (compiled_hook_reader true true (Installed true,0))|
    exact (compiled_hook_reader false true (Installed true,0))].
Qed.

Example clear_paths accept b :
  completed_hook accept 22 [2;12] (Installed b,0) (Some 12) (Returned 12) (Installed b,1) ∧
  completed_hook accept 22 [2;12] (Installed b,1) None (Raised 15) (Installed b,2).
Proof.
  split; [exact (compiled_hook_missing accept (Installed b,0))|
    exact (compiled_hook_missing accept (Installed b,1))].
Qed.
