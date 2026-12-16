From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph StackProgram
  SavedGlobalModel BoundGraph BoundDescriptor BoundProgram BoundOwnership BoundTyping.

Section Service.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state method_world nat)}.
  Variable γ : object_names.
  Variable δ : gname.

  Theorem bound_method_service :
    ⊢ call_spec method_calls
      (physical δ (graph_runtime method_heap γ id (method_extra γ))) (root γ)
      (stack_call method_program δ).
  Proof.
    iApply (link_graph_stack method_dispatch method_api method_bodies 7 γ
      method_heap (method_extra γ) δ).
    - apply method_native.
    - intros w. exists (global_plain []). rewrite /object_at prior_entries; [done|lia].
    - by iIntros (w) "$".
    - apply method_ready.
  Qed.
End Service.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state method_world nat)].

(* The graph initially needs only the registry's two code roots, the
   caller and its positional arguments. Every saved wrapper is tracked
   by the ordinary frame and call rules. *)
Theorem bound_method_safe w :
  adequate (Λ:=stack_language method_program) NotStuck
    (Dispatching 10 method_args []) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit method_calls method_heap 10 method_args w out σ.1).
Proof.
  apply (graph_stack_safe method_program method_calls method_heap resources method_extra
    _ _ _ method_codes).
  - apply method_closed.
  - apply Forall_app. split; first apply method_code_live.
    constructor; first (exists (global_plain [9;11]); rewrite /object_at prior_entries; [done|lia]).
    constructor; first (exists (global_plain [4;11]); rewrite /object_at prior_entries; [done|lia]).
    constructor; [exists global_receiver; rewrite /object_at prior_entries; [done|lia]|done].
  - by iIntros (γ) "H _ Hcodes"; iFrame.
  - intros Hinv γ δ. apply bound_method_service.
Qed.
