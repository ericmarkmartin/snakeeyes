From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace Lookup HookOverride
  RetainedHook Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList HookOverride.
From SnakeEyes.Palladium Require Import Language ExpressionEffects ExpressionHook
  ExpressionHookOwnership ExpressionHookSafety StackWP StackRuns StackGraph StackProgram
  StackCallbacks StackCallbackGraph.

Section Safety.
  Variable model : lookup_model hook_world nat unit.
  Local Notation p := (callback_program model).
  Local Notation m := (callback_semantics model).
  Local Notation resources := field_resources.
  Local Notation initial := (field_heap hook_start).

  Definition callback_safe f xs :=
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (hook_start,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m field_heap f xs hook_start out σ.1).

  Variable expected : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hstep : reader_update (Σ:=resources) model expected final.

  (* There are no external ownership or callback premises left here.
     Starting the stack only requires live inputs. The fresh store
     also holds the extra reference to the displaced descriptor. *)
  Theorem callbacks_safe f xs :
    Forall (live initial) (f :: xs) -> callback_safe f xs.
  Proof.
    intros Hinputs.
    apply (graph_stack_safe p m field_heap resources callback_resources f xs hook_start [4]).
    - apply hook_closed.
    - constructor; [by exists old_hook|done].
    - iIntros (γ) "Hfacts _ H4". iEval (rewrite /list_roots big_sepL_singleton) in "H4".
      iModIntro. by iFrame.
    - intros Hinv γ δ.
      apply (link_graph_stack callback_route (field_api model) callback_bodies 7 γ
        field_heap (callback_resources γ) δ).
      + exact callback_arity.
      + intros [[] es]; by exists hook_object.
      + by iIntros (w) "H"; iModIntro.
      + intros key g ys w Hsel. by apply (callback_ready _ _ _ Hstep).
  Qed.

  Definition relay_stack_result :=
    callback_safe 13 [10;11] ∧
    (∀ r w, stack_terminates p (Dispatching 13 [10;11] []) (hook_start,None) r w <->
      r = name_exception (λ _ : unit, 7) expected ∧ w = final).

  Theorem relay_stack_verified : relay_stack_result.
  Proof.
    split.
    - apply callbacks_safe. repeat constructor; by exists hook_object.
    - by apply stack_relay_trace, Hstep.
  Qed.

  Theorem echo_stack_verified x :
    live initial x ->
    callback_safe 13 [15;x] ∧
    (∀ r w, stack_terminates p (Dispatching 13 [15;x] []) (hook_start,None) r w <->
      r = Returned x ∧ w = hook_start).
  Proof.
    intros Hx. split.
    - apply callbacks_safe. constructor; [by exists hook_object|].
      constructor; [by exists hook_object|by constructor].
    - intros r w. rewrite call_termination. exact (stack_echo_call model x hook_start r w).
  Qed.
End Safety.

Example callback_returns_name :
  relay_stack_result (retained_lookup plain_hooks) (Returned 6) retained_success.
Proof. apply relay_stack_verified, reader_success. Qed.

Example callback_transfers_error :
  relay_stack_result (retained_lookup propagate_base) (Raised tt) retained_error.
Proof. apply relay_stack_verified, reader_failure. Qed.
