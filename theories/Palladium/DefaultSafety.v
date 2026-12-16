From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph FrameTrace SortCheck BlockControl Normalize NormalizeRuns KeywordExpression
  KeywordPack KeywordEntry KeywordNativeRuns KeywordLowered
  SavedGlobalModel DefaultModel DefaultProgram DefaultResults DefaultTyping.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state default_world nat)].
Definition lowered_defaults :=
  mixed default_dispatch
    (block_participant default_api (λ k, normalize_body (default_bodies k))) default_adapter.
Local Notation start := (Dispatching 10 [3] []).
Local Notation initial phase := ((false,phase) : default_world).

Lemma analyzed_defaults f xs w key :
  default_dispatch f xs w = PythonFrame key ->
  is_Some (analyze_frame (default_bodies key) (length xs)).
Proof.
  intros Hsel. apply default_frame_shape in Hsel.
  destruct key; [destruct Hsel as [_ ->]|destruct Hsel as [_ [x ->]]|destruct Hsel as [_ [x ->]]];
    by eexists; reflexivity.
Qed.

Lemma default_call_spec
    `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state default_world nat)} γ δ :
  ⊢ call_spec default_calls
    (physical δ (graph_runtime default_heap γ id (default_extra γ)))
    (root γ) (stack_call lowered_defaults δ).
Proof.
  apply (link_lowered_keywords default_strings default_signature 7 default_dispatch
    default_api default_bodies γ default_heap (default_extra γ) δ).
  - exact tuple_defaults_live.
  - intros w. by exists (global_plain []).
  - by iIntros (u) "$".
  - apply analyzed_defaults.
  - apply default_ready.
Qed.

Lemma linked_default_site
    `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state default_world nat)} γ δ :
  ⊢ site_spec (physical δ (graph_runtime default_heap γ id (default_extra γ))) (root γ)
    selected_defaults 8 (site_shape call_site) (packed_entry 8 (stack_call lowered_defaults δ)).
Proof.
  iApply (registered_entry default_calls _ _ _ _ _ actual_defaults); [done|apply registered_site|].
  by iApply default_call_spec.
Qed.

(* The initial program owns only the caller, its argument and the
   three captured constants. A separate result or pending exception
   root crosses each return. The final edge identifies the actual
   default tuple at that point. *)
Theorem default_client_safe {F N C K}
    (program : procedures default_world nat nat F N C K)
    (meaning : call_semantics default_world nat nat F N)
    (Hresults : ∀ f xs w r u, call meaning f xs w r u -> call default_calls f xs w r u)
    (Hlink : ∀ `{!invGS resources} γ δ, ⊢ call_spec (Σ:=resources) meaning
      (physical δ (graph_runtime default_heap γ id (default_extra γ)))
      (root γ) (stack_call program δ)) phase :
  adequate (Λ:=stack_language program) NotStuck start (initial phase,None)
    (λ out σ, out = output_default phase ∧ σ = (final_default phase,pending out) ∧
      heap_closed (default_heap σ.1) ∧
      Forall (live (default_heap σ.1)) [exit_identity out;10;3] ∧
      field_at (default_heap σ.1) 3 defaults_key = Some (current_tuple (final_default phase))).
Proof.
  have Hsafe : adequate (Λ:=stack_language program) NotStuck start (initial phase,None)
      (λ out σ, σ.2 = pending out ∧
        stack_graph_exit meaning default_heap 10 [3] (initial phase) out σ.1).
  { apply (graph_stack_safe program meaning default_heap resources default_extra
      _ _ _ site_constants).
    - apply default_closed.
    - apply Forall_app. split; first apply site_constants_live.
      constructor; first by exists (global_plain [9;11]).
      constructor; [by exists (stored_function (initial phase))|done].
    - by iIntros (γ) "H _ Hcap"; iFrame.
    - exact Hlink. }
  destruct Hsafe as [Hdone Hsteps]. constructor; last done.
  intros rest [u err] r Hrun.
  destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
  apply Hresults, (default_outcome phase) in Hcall as [-> Hu]. cbn [fst snd] in Hu,He. subst u err.
  split; first done. split; first done. split; first done. split; first done. apply tuple_stored.
Qed.

Theorem lowered_defaults_safe phase :
  adequate (Λ:=stack_language lowered_defaults) NotStuck start (initial phase,None)
    (λ out σ, out = output_default phase ∧ σ = (final_default phase,pending out) ∧
      heap_closed (default_heap σ.1) ∧
      Forall (live (default_heap σ.1)) [exit_identity out;10;3] ∧
      field_at (default_heap σ.1) 3 defaults_key = Some (current_tuple (final_default phase))).
Proof.
  apply (default_client_safe lowered_defaults default_calls); first by intros.
  intros Hinv γ δ. apply default_call_spec.
Qed.

Theorem lowered_defaults_exact phase out u :
  stack_terminates lowered_defaults start (initial phase,None) out u <->
    out = output_default phase ∧ u = final_default phase.
Proof.
  rewrite call_termination (normalized_calls default_api default_bodies default_dispatch
    default_adapter analyzed_defaults). apply default_outcome.
Qed.

(* First error and second error use the same identity. The surviving
   defaults tuple distinguishes how far evaluation progressed. *)
Example keyword_call_outcomes :
  stack_terminates lowered_defaults start (initial None,None) (Returned 12) (initial None) ∧
  stack_terminates lowered_defaults start (initial (Some false),None)
    (Raised 7) (true,Some false) ∧
  stack_terminates lowered_defaults start (initial (Some true),None)
    (Raised 7) (initial (Some true)).
Proof. by rewrite !lowered_defaults_exact. Qed.

Example stale_default_rejected :
  ¬ stack_terminates lowered_defaults start (initial None,None) (Returned 13) (initial None).
Proof. by rewrite lowered_defaults_exact; naive_solver. Qed.

(* Ordinary object calls can still target the adapter with the wrong
   arity or a non-function. Both take the explicit error route. *)
Example rejected_sites :
  let w := initial None in
  stack_terminates lowered_defaults (Dispatching 8 [3;2] []) (w,None) (Raised 7) w ∧
  stack_terminates lowered_defaults (Dispatching 8 [2;2;12] []) (w,None) (Raised 7) w.
Proof.
  intros w. split; rewrite call_termination
    (normalized_calls default_api default_bodies default_dispatch default_adapter analyzed_defaults)
    (call_selected default_calls 8 _ w (NativeEntry (site_shape call_site)) eq_refl).
  all: by apply (proj2 (enter_keywords default_strings default_signature 7
    default_dispatch default_python _ _ _ _ _ _)).
Qed.
