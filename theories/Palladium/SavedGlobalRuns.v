From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop CallStack.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionTransition StackWP
  ForcedSteps ForcedStack ForcedCalls SavedGlobalModel SavedGlobalProgram
  SavedGlobalSafety SavedGlobalSteps.

Local Notation trace := (forced (stack_sequence binding_program)).
Local Notation append := (forced_append _ _ _ _ _ _ _ _ _).
Local Notation start := (Dispatching 10 outer_args []).

(* The second occurrence resolves to Echo. It produces the third
   argument. Only then does the first occurrence get called. *)
Lemma call_saved_target ks f :
  trace 10 (Returning (Returned 2) (suspended (after_switch f) :: ks)) (EchoInstalled,None)
    (Dispatching f picker_args (suspended after_picker :: ks)) (EchoInstalled,None).
Proof.
  exact (append (outer_resolves_again ks f)
    (append (outer_echo _) (outer_applies_saved ks f))).
Qed.

Lemma global_mutation w :
  trace (7 + switch_cost w) start (w,None)
    (Returning (switch_answer w) [suspended (after_switch (selected_target w))])
    (EchoInstalled,pending (switch_answer w)).
Proof. exact (append (outer_suspends [] w) (switch_returns _ w)). Qed.

Definition outer_answer w : api_result nat nat :=
  match w with PickInstalled => Returned 12 | _ => Raised 7 end.
Definition outer_cost w :=
  match w with PickInstalled => 31 | PickAndRaise => 15 | EchoInstalled => 28 end.

Theorem outer_forced w :
  trace (outer_cost w) start (w,None)
    (CallStack.Finished (outer_answer w)) (EchoInstalled,pending (outer_answer w)).
Proof.
  destruct w.
  - exact (append (global_mutation PickInstalled)
      (append (call_saved_target [] 5)
        (append (picker_returns _) (append (outer_returns [])
          (force_finish binding_program EchoInstalled (Returned 12)))))).
  - exact (append (global_mutation PickAndRaise)
      (append (outer_error [] (after_switch 5))
        (force_finish binding_program EchoInstalled (Raised 7)))).
  - exact (append (global_mutation EchoInstalled)
      (append (call_saved_target [] 8)
        (append (echo_arity_error _) (append (outer_error [] after_picker)
          (force_finish binding_program EchoInstalled (Raised 7)))))).
Qed.

Theorem outer_trace w k out σ :
  nsteps (Λ := stack_language binding_program) k ([start],(w,None)) []
      ([CallStack.Finished out],σ) <->
    k = outer_cost w ∧ out = outer_answer w ∧ σ = (EchoInstalled,pending (outer_answer w)).
Proof. exact (forced_exact _ _ _ _ _ _ _ _ _ (outer_forced w)). Qed.

Theorem outer_effect w :
  effect_at (call binding_calls 10 outer_args) w (outer_answer w) EchoInstalled.
Proof. apply (forced_call _ _ _ _ _ _ _ (outer_forced w)). Qed.

Theorem outer_expression w :
  effect_at (frame_execution (global_bodies Outer) effective_binding outer_args)
    w (outer_answer w) EchoInstalled.
Proof.
  apply (forced_python_entry global_dispatch binding_api global_bodies _ Outer 10
    outer_args w (outer_cost w)); [done|apply outer_forced].
Qed.

Theorem outer_adequacy w :
  adequate (Λ := stack_language binding_program) NotStuck start (w,None)
    (λ out σ, out = outer_answer w ∧ σ = (EchoInstalled,pending (outer_answer w)) ∧
      heap_closed (binding_heap σ.1) ∧
      Forall (live (binding_heap σ.1)) (exit_identity out :: 10 :: outer_args)).
Proof.
  eapply (exact_call_post binding_program _ _ _ _ _
    (λ r after, heap_closed (binding_heap after) ∧
      Forall (live (binding_heap after)) (exit_identity r :: 10 :: outer_args))).
  - apply outer_effect.
  - apply global_stack_safe.
Qed.

(* The next caller sees the replacement even if the first caller had
   to catch and clear an exception. Echo cannot accept four arguments. *)
Corollary later_activation abort r after :
  call binding_calls 10 outer_args (original_binding abort) r after ->
  effect_at (call binding_calls 10 outer_args) after (Raised 7) EchoInstalled.
Proof.
  intros Hrun. apply outer_effect in Hrun as [_ ->]. exact (outer_effect EchoInstalled).
Qed.
