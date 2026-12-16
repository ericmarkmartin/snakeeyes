From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Collection Tracing
  Result Effects EffectTrace Attributes AttributeHook Interop CallStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language ExpressionTransition StackWP StackGraph StackRuns
  RootOnly GetterHeap GetterOutcome HookStackGraph HookStackProgram HookStackOutcome HookStackTyping
  HookStackLink.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state hook_state nat)].
Local Notation start f xs := (Dispatching f xs []).

(* The sweep here uses exactly the callable, arguments and the exit
   root (either result or pending exception). Intermediate roots held
   by a suspended primary and its saved fallback are gone. *)
Definition retired_edges w rs :=
  let remaining := sweep (hooked_heap w) rs in
  (saved_hook w = 29 -> (live remaining 27 <-> 27 ∈ rs)) ∧
  (w.1 = Replaced -> (live remaining 14 <-> 14 ∈ rs)).

Lemma after_sweep w xs :
  Forall (live (hooked_heap w)) xs ->
  retired_edges w (list_to_set_disj xs).
Proof.
  intros Hall. have Hr : rooted (hooked_heap w) (list_to_set_disj xs).
  { intros x. rewrite elem_of_list_to_set_disj. by apply Forall_forall. }
  split; first by intros H; apply hook_sweep.
  intros H. apply root_only; [apply hooked_closed|exact Hr|].
  apply check_no_incoming_ok. destruct w as [phase k]. cbn in H. subst phase.
  vm_compute; reflexivity.
Qed.

Section Safety.
  Variable accept : bool.
  Local Notation p := (hooked_stack accept).
  Local Notation m := (hooked_semantics accept).
  Local Notation machine := (stack_language p).

  Theorem hooks_safe f xs w :
    Forall (live (hooked_heap w)) (f :: xs) ->
    adequate (Λ:=machine) NotStuck (start f xs) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m hooked_heap f xs w out σ.1).
  Proof.
    intros Hlive.
    apply (graph_stack_safe p m hooked_heap resources hook_extra _ _ _ []).
    - apply hooked_closed.
    - exact Hlive.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ. apply linked_hooks.
  Qed.

  Definition hook_verified f xs w reply u :=
    adequate (Λ:=machine) NotStuck (start f xs) (w,None)
      (λ out σ, out = reply ∧ σ = (u,pending out) ∧
        heap_closed (hooked_heap σ.1) ∧
        Forall (live (hooked_heap σ.1)) (exit_identity out :: f :: xs) ∧
        retired_edges σ.1 (list_to_set_disj (exit_identity out :: f :: xs))) ∧
    stack_terminates p (start f xs) (w,None) reply u.

  Lemma exact_hooks f xs w reply u :
    Forall (live (hooked_heap w)) (f :: xs) ->
    effect_at (hooked_calls accept f xs) w reply u ->
    hook_verified f xs w reply u.
  Proof.
    intros Hl Hex. split; last by rewrite call_termination; apply Hex.
    destruct (hooks_safe f xs w Hl) as [Hdone Hsteps]. constructor; last done.
    intros rest [v e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hrel & Hclosed & Hlive).
    cbn [fst snd] in He,Hrel,Hclosed,Hlive.
    apply Hex in Hrel as [-> ->]. subst e.
    split; first done. split; first done. split; first done. split; first done.
    by apply after_sweep.
  Qed.

  Theorem hooked_reader_safe again w :
    hook_verified (reader again) [2] w (field_reply accept again w) (field_after accept w).
  Proof.
    apply exact_hooks; last apply reader_result_at.
    apply check_roots_exact. by destruct again.
  Qed.

  Theorem hooked_missing_safe w :
    hook_verified 22 [2;12] w (backup_reply w 12) (after_hook_clear w).
  Proof. apply exact_hooks; [by apply check_roots_exact|apply missing_at]. Qed.

  Theorem hooked_alias_safe w : hook_verified 22 [2;2] w (Raised 31) w.
  Proof. apply exact_hooks; [by apply check_roots_exact|apply ill_typed_at]. Qed.
End Safety.

Example saved_fallback :
  hook_verified true 10 [2] (Installed true,0) (Returned 6) (Replaced,1) ∧
  hook_verified true 24 [2] (Installed true,0) (Returned 13) (Replaced,1) ∧
  hook_verified false 24 [2] (Installed true,0) (Raised 7) (Replaced,0).
Proof.
  split; first exact (hooked_reader_safe true false (Installed true,0)).
  split; [exact (hooked_reader_safe true true (Installed true,0))|
    exact (hooked_reader_safe false true (Installed true,0))].
Qed.

Example saved_after_clear accept b :
  hook_verified accept 22 [2;12] (Installed b,0) (Returned 12) (Installed b,1) ∧
  hook_verified accept 22 [2;12] (Installed b,1) (Raised 15) (Installed b,2).
Proof.
  split; [exact (hooked_missing_safe accept (Installed b,0))|
    exact (hooked_missing_safe accept (Installed b,1))].
Qed.
