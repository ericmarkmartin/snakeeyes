From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph StackProgram
  InvocationContracts SavedGlobalModel SavedGlobalGraph LateLookup LateDispatch LateTyping.

Section Service.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state lookup_world nat)}.
  Variable allowed mutable : bool.
  Variable γ : object_names.
  Variable δ : gname.

  (* Clients keep the semantics of the original dispatcher, while
     this binding executes the checked program on an arbitrary stack. *)
  Theorem checked_lookup_service :
    ⊢ call_spec (logged_calls allowed mutable)
      (physical δ (graph_runtime lookup_heap γ id (lookup_extra γ))) (root γ)
      (stack_call (late_program allowed mutable) δ).
  Proof.
    iApply (checked_call_spec _ _ _ _ _ _ _ (logged_evidence allowed mutable _)).
    iApply (link_graph_stack (late_select mutable) (logged_api allowed) logged_bodies 7 γ
      lookup_heap (lookup_extra γ) δ).
    - apply late_native.
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - apply late_ready.
  Qed.
End Service.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state lookup_world nat)].

Theorem late_safe allowed mutable w :
  adequate (Λ := stack_language (late_program allowed mutable)) NotStuck
    (Dispatching 10 logged_args []) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit (logged_calls allowed mutable) lookup_heap 10 logged_args w out σ.1).
Proof.
  apply (graph_stack_safe (late_program allowed mutable) (logged_calls allowed mutable)
    lookup_heap resources lookup_extra _ _ _ []).
  - apply binding_closed.
  - constructor; first by exists (global_plain [9;11]).
    constructor; first by exists (global_plain [4;11]).
    constructor; [by exists global_receiver|constructor].
  - by iIntros (γ) "H _ _"; iFrame.
  - intros Hinv γ δ. apply checked_lookup_service.
Qed.
