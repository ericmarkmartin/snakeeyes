From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeStack
  CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionTransition
  StackWP StackProgram SavedGlobalModel SavedGlobalProgram SavedGlobalSupport SavedGlobalTyping
  SavedGlobalRuns ServiceUse ServiceFrame ServiceStack ServiceRuns ServiceLink.

(* target(x, switch(x), target(y), x). Both reads use the literal
   identity 12. They still perform two separate runtime lookups. *)
Definition global_access (use : service_use nat) : bool :=
  match use with
  | GlobalRead 12 | AttributeRead 2 13 => true
  | _ => false
  end.

Definition global_subset := stack_program global_dispatch
  (restrict_runtime global_access binding_api) global_bodies 7.

Example global_sites :
  snd <$> service_plan (global_bodies Outer) outer_args =
    Some [GlobalRead 12;GlobalRead 12] ∧
  snd <$> service_plan (global_bodies Switch) [2] = Some [AttributeRead 2 13] ∧
  installed_body (λ _ : service_use nat, false) (global_bodies Pick) [2;2;12;2] = true.
Proof. by repeat split. Qed.

Lemma global_installed : registry_installed global_access global_dispatch global_bodies.
Proof.
  intros key f xs w Hselect. apply global_python in Hselect.
  destruct key; destruct Hselect as [_ H].
  - by subst xs.
  - by subst xs.
  - by rewrite /installed_body /service_plan H.
Qed.

Section Link.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}.

  Theorem global_subset_link γ δ :
    ⊢ call_spec (stack_semantics global_subset)
      (physical δ (graph_runtime binding_heap γ id (global_extra γ))) (root γ)
      (stack_call global_subset δ).
  Proof.
    iApply (link_installed global_access global_dispatch binding_api global_bodies 7 γ
      binding_heap (global_extra γ) δ).
    - apply global_installed.
    - apply global_native.
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - apply global_ready.
  Qed.
End Link.

Theorem global_subset_trace w k out σ :
  language.nsteps (Λ:=stack_language global_subset) k ([Dispatching 10 outer_args []],(w,None)) []
      ([CallStack.Finished out],σ) <->
    k = outer_cost w ∧ out = outer_answer w ∧ σ = (EchoInstalled,pending (outer_answer w)).
Proof.
  rewrite (restricted_steps global_access global_dispatch global_bodies
    (callbacks (reject_call 7)) global_installed binding_api). apply outer_trace.
Qed.

Theorem global_subset_safe w :
  adequate (Λ:=stack_language global_subset) NotStuck (Dispatching 10 outer_args []) (w,None)
    (λ out σ, out = outer_answer w ∧ σ = (EchoInstalled,pending (outer_answer w)) ∧
      heap_closed (binding_heap σ.1) ∧
      Forall (live (binding_heap σ.1)) (exit_identity out :: 10 :: outer_args)).
Proof.
  apply (restricted_adequacy global_access global_dispatch global_bodies
    (callbacks (reject_call 7)) global_installed binding_api). apply outer_adequacy.
Qed.
