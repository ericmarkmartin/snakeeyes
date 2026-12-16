From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects HookOverride RetainedHook
  Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList HookOverride Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition
  ExpressionHookOwnership ExpressionHookSafety StackWP StackRuns StackGraph StackProgram
  StackCallbackGraph ServiceUse FutureLink ForcedCalls DynamicName DynamicLookup DynamicPaths
  DynamicOwnership.

Section Dynamic.
  Variable fails : bool.
  Local Notation p := (name_subset fails).
  Local Notation m := (stack_semantics p).
  Local Notation start := (Dispatching 13 name_args []).
  Local Notation answer := (name_answer fails).
  Local Notation after := (name_final fails).

  Lemma dynamic_link `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state hook_world nat)} γ δ :
    ⊢ call_spec m (physical δ (graph_runtime field_heap γ id (callback_resources γ))) (root γ)
        (stack_call p δ).
  Proof.
    iApply (link_path name_route (name_full fails) (restrict_runtime field_only (name_full fails))
      name_bodies 7 γ field_heap (callback_resources γ) δ).
    - exact (name_paths fails field_only eq_refl).
    - exact name_arity.
    - intros [[] events]; by exists hook_object.
    - by iIntros (w) "H"; iModIntro.
    - apply name_ready.
  Qed.

  Definition dynamic_safe f xs :=
    adequate (Λ:=stack_language p) NotStuck (Dispatching f xs []) (hook_start,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m field_heap f xs hook_start out σ.1).

  Theorem name_initialized f xs :
    Forall (live (field_heap hook_start)) (f :: xs) -> dynamic_safe f xs.
  Proof.
    intros Hinputs.
    apply (graph_stack_safe p m field_heap field_resources callback_resources f xs hook_start [4]).
    - apply hook_closed.
    - constructor; [by exists old_hook|done].
    - iIntros (γ) "Hfacts _ H4". iEval (rewrite /list_roots big_sepL_singleton) in "H4".
      iModIntro. by iFrame.
    - intros. apply dynamic_link.
  Qed.

  Theorem name_verified :
    adequate (Λ:=stack_language p) NotStuck start (hook_start,None)
      (λ out σ, out = answer ∧ σ = (after,pending answer) ∧ heap_closed (field_heap σ.1) ∧
        Forall (live (field_heap σ.1)) (exit_identity out :: 13 :: name_args)).
  Proof.
    apply (exact_call_post p 13 name_args hook_start answer after
      (λ out w, heap_closed (field_heap w) ∧
        Forall (live (field_heap w)) (exit_identity out :: 13 :: name_args))).
    - apply name_subset_at.
    - apply name_initialized.
      constructor; [by exists hook_object|]. constructor; [by exists hook_subject|].
      repeat constructor; by exists hook_object.
  Qed.

  Theorem name_termination out w :
    stack_terminates p start (hook_start,None) out w <-> out = answer ∧ w = after.
  Proof. rewrite call_termination. exact (name_subset_at fails out w). Qed.
End Dynamic.

Example after_relay_returns_self :
  stack_terminates (name_subset false) (Dispatching 13 name_args []) (hook_start,None)
    (Returned 2) (retained_reread retained_success).
Proof. by apply name_termination. Qed.

Example failed_relay_skips_lookup :
  stack_terminates (name_subset true) (Dispatching 13 name_args []) (hook_start,None)
    (Raised 7) retained_error.
Proof. by apply name_termination. Qed.
