From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Interop CallStack
  CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep ExpressionTransition StackWP
  StackProgram FrameTrace SequentialRuns SavedGlobalModel SavedGlobalGraph SavedGlobalProgram
  SavedGlobalSupport NormalizeRuns NormalizeLink RelayBinding RelayTyping RelaySafety
  HandlerControl HandlerRuns HandlerAssets HandlerSafety HandlerProjection RelayHandler.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat); handlersΣ nat].
Local Notation p := (λ _ : handler_stack nat, relay_lowered).
Local Notation inner := (scope_program p).
Local Notation seq s k := (handler_sequence inner s (callback_start (handler_id k))).
Local Notation start s := (run_scope inner s None (Dispatching 10 [3] [])).
Local Notation changed := (binding_heap EchoInstalled).

Lemma handler_live k w : live (binding_heap w) (handler_id k).
Proof.
  destruct k; [by exists (global_plain [])|by exists (global_plain [6])|
    by exists (global_plain [9;11])].
Qed.

Lemma prior_live w : Forall (live (binding_heap w)) (handled_ids prior_scope).
Proof.
  change (Forall (live (binding_heap w)) [7;7]).
  have H7 : live (binding_heap w) 7 by exists (global_plain []). by repeat constructor.
Qed.

Lemma rescue_inputs s k w :
  Forall (live (binding_heap w)) (handled_ids s) ->
  Forall (live (binding_heap w)) (relay_captures ++ handler_inputs s 10 [3] (handler_id k)).
Proof.
  intros Hs. apply Forall_app. split; first apply relay_captures_live.
  constructor; first by exists (global_plain [9;11]).
  constructor; first apply handler_live.
  constructor; [by exists (global_plain [4;11])|done].
Qed.

(* Even when 7 is pending again, the two outer references to 7 and
   the handler itself survive. On success, 7 can instead be an owned
   result. No handler runs on the initial success path. *)
Theorem relay_handler_safe s k w :
  Forall (live (binding_heap w)) (handled_ids s) ->
  adequate (Λ:=sequential_language (seq s k)) NotStuck (start s) (w,None)
    (λ r σ, r = (s,rescue_result w k) ∧ σ = (EchoInstalled,pending r.2) ∧
      heap_closed changed ∧ Forall (live changed)
        (exit_identity r.2 :: handler_inputs s 10 [3] (handler_id k))).
Proof.
  intros Hlive.
  destruct (graph_handler_safe p (λ _,relay_calls) binding_heap s 10 [3] (handler_id k) w
    resources relay_extra relay_captures (binding_closed w) (rescue_inputs _ _ _ Hlive)
    ltac:(by iIntros (γ) "H _ Hcap"; iFrame) ltac:(by iIntros (γ u e) "$")
    ltac:(intros Hinv γ δ t; apply relay_call_spec)) as [Hdone Hsteps].
  constructor; last done. intros rest [u err] [t r] Hrun.
  destruct (Hdone rest _ _ Hrun) as (Ht & He & Hcall & Hheap & Hinputs).
  apply (rescue_effect s k w) in Hcall as [Hr Hu]. cbn [fst snd] in Ht, He, Hr, Hu.
  by subst t err r u.
Qed.

Theorem relay_handler_exact s k w t r u err :
  (∃ n, completes_in (seq s k) n (start s) (w,None) (t,r) (u,err)) <->
    t = s ∧ err = pending r ∧ r = rescue_result w k ∧ u = EchoInstalled.
Proof.
  rewrite (handler_execution p s (handler_id k) 10 [3]).
  have Hsame : ∀ t f xs v out after, call (stack_semantics (p t)) f xs v out after <->
      call relay_calls f xs v out after.
  { intros scope f xs v out after. by rewrite (normalized_calls binding_api relay_bodies relay_dispatch
      (callbacks (reject_call 7)) relay_analyzed). }
  by rewrite (handled_congr _ (λ _, relay_calls) Hsame) (rescue_effect s k w).
Qed.
