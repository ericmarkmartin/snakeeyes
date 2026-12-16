From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackGraph
  SavedGlobalModel BoundGraph BoundDescriptor BoundProgram BoundOwnership BoundTyping BoundResults
  NormalizeMethod NormalizeLink.

Section Service.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state method_world nat)}.
  Variable γ : object_names.
  Variable δ : gname.

  (* Original public contract, normalized operational implementation.
     The descriptor, allocation and class-edit proofs are reused. *)
  Theorem normalized_method_service :
    ⊢ call_spec method_calls
      (physical δ (graph_runtime method_heap γ id (method_extra γ))) (root γ)
      (stack_call method_normalized δ).
  Proof.
    iApply (link_normalized_stack method_dispatch method_api method_bodies 7 γ
      method_heap (method_extra γ) δ).
    - apply method_native.
    - intros w. exists (global_plain []). rewrite /object_at prior_entries; [done|lia].
    - by iIntros (w) "$".
    - apply method_checked.
    - apply method_ready.
  Qed.
End Service.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state method_world nat)].

Lemma generated_method_safe w :
  adequate (Λ:=stack_language method_normalized) NotStuck
    (Dispatching 10 method_args []) (w,None)
    (λ out σ, σ.2 = pending out ∧
      stack_graph_exit method_calls method_heap 10 method_args w out σ.1).
Proof.
  apply (graph_stack_safe method_normalized method_calls method_heap resources method_extra
    _ _ _ method_codes).
  - apply method_closed.
  - apply Forall_app. split; first apply method_code_live.
    constructor; first (exists (global_plain [9;11]); rewrite /object_at prior_entries; [done|lia]).
    constructor; first (exists (global_plain [4;11]); rewrite /object_at prior_entries; [done|lia]).
    constructor; [exists global_receiver; rewrite /object_at prior_entries; [done|lia]|done].
  - by iIntros (γ) "H _ Hcodes"; iFrame.
  - intros Hinv γ δ. apply normalized_method_service.
Qed.

(* The original result theorem now applies to the actual block stack,
   including replacement dispatch and raising after the edit. *)
Theorem generated_method_adequacy phase history :
  adequate (Λ:=stack_language method_normalized) NotStuck
    (Dispatching 10 method_args []) ((phase,history),None)
    (λ out σ, out = method_answer phase ∧
      σ = (method_after (phase,history),pending out) ∧ heap_closed (method_heap σ.1) ∧
      Forall (live (method_heap σ.1)) (exit_identity out :: 10 :: method_args)).
Proof.
  apply adequate_alt. intros threads [u err] Hrun.
  destruct (proj1 (adequate_alt _ _ _ _) (generated_method_safe (phase,history))
    _ _ Hrun) as [Hpost Hprogress]. split; last done. intros r rest Hdone.
  destruct (Hpost _ _ Hdone) as (He & Hcall & Hlive).
  apply (bound_outer_at phase history) in Hcall as [-> Hafter].
  cbn [fst snd] in Hafter, He. by subst err u.
Qed.
