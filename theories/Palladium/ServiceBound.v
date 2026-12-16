From Stdlib Require Import Lia.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeStack
  CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionTransition
  StackWP StackRuns StackProgram SavedGlobalModel BoundGraph BoundProgram BoundOwnership
  BoundTyping BoundResults BoundCases ServiceUse ServiceFrame ServiceStack ServiceRuns ServiceLink.

(* x.target(switch(x)). This time target is an attribute on object
   2. Its bound method retains the old function across the edit. *)
Definition method_uses (use : service_use nat) : bool :=
  match use with
  | AttributeRead 2 12 | AttributeRead 2 13 => true
  | _ => false
  end.
Definition method_subset := stack_program method_dispatch
  (restrict_runtime method_uses method_api) method_bodies 7.

Example method_sites :
  snd <$> service_plan (method_bodies MethodOuter) method_args =
    Some [AttributeRead 2 12] ∧
  snd <$> service_plan (method_bodies MethodSwitch) [2] = Some [AttributeRead 2 13] ∧
  snd <$> service_plan (method_bodies (BoundForward 5)) [2] = Some [].
Proof. by repeat split. Qed.

Lemma method_installed : registry_installed method_uses method_dispatch method_bodies.
Proof.
  intros key f xs w Hselect. apply method_python in Hselect.
  destruct key; cbn in Hselect; destruct Hselect as [Hf Hxs].
  - by subst xs.
  - by subst xs.
  - by rewrite /installed_body /service_plan Hxs.
  - by rewrite /installed_body /service_plan Hxs.
  - by rewrite /installed_body /service_plan Hf.
Qed.

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state method_world nat)}.

  Theorem method_subset_link γ δ :
    ⊢ call_spec (stack_semantics method_subset)
      (physical δ (graph_runtime method_heap γ id (method_extra γ))) (root γ)
      (stack_call method_subset δ).
  Proof.
    iApply (link_installed method_uses method_dispatch method_api method_bodies 7 γ
      method_heap (method_extra γ) δ).
    - apply method_installed.
    - apply method_native.
    - intros w. exists (global_plain []). rewrite /object_at prior_entries; [done|lia].
    - by iIntros (w) "$".
    - apply method_ready.
  Qed.
End Link.

Theorem method_subset_safe phase history :
  adequate (Λ:=stack_language method_subset) NotStuck
    (Dispatching 10 method_args []) ((phase,history),None)
    (λ out σ, out = method_answer phase ∧
      σ = (method_after (phase,history),pending out) ∧ heap_closed (method_heap σ.1) ∧
      Forall (live (method_heap σ.1)) (exit_identity out :: 10 :: method_args)).
Proof.
  apply (restricted_adequacy method_uses method_dispatch method_bodies
    (callbacks (reject_call 7)) method_installed method_api). apply bound_method_adequacy.
Qed.

Corollary method_subset_returns phase history :
  stack_terminates method_subset (Dispatching 10 method_args []) ((phase,history),None)
    (method_answer phase) (method_after (phase,history)).
Proof.
  rewrite call_termination (restricted_calls method_uses method_dispatch method_bodies
    (callbacks (reject_call 7)) method_installed method_api). by apply bound_outer_at.
Qed.
