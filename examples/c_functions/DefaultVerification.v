From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph FrameTrace ServiceRegistration SavedGlobalModel DefaultModel DefaultProgram
  DefaultTyping DefaultResults DefaultMembers.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedPrograms NestedSafety
  CallbackProjection CallbackGraph KeywordCallbacks DefaultHistory.

Local Open Scope nat_scope.
Local Notation world := ((default_world * list nat) * state)%type.
Local Notation initial phase := ((false,phase) : default_world).
Local Notation start := (Dispatching 10 [3] []).

Definition default_post phase log σ (r : api_result nat nat) (s : world * option nat) :=
  let heap := default_heap s.1.1.1 in
  r = output_default phase ∧ s.2 = pending r ∧
  s.1.1 = (final_default phase,default_log phase log) ∧
  preserved σ s.1.2 ∧ (phase ≠ None -> s.1.2 = σ) ∧
  heap_closed heap ∧ Forall (live heap) [exit_identity r;10;3] ∧
  field_at heap 3 defaults_key = Some (current_tuple (final_default phase)).

Section Example.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Local Notation p := (compiled_defaults ptr syms).
  Local Notation m := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=list nat) default_heap).
  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Lemma compiled_default_link `{!invGS Σ} γ δ :
    ⊢ call_spec (Σ:=Σ) m (physical δ (graph_runtime graph γ id (method_resources syms (default_extra γ))))
      (root γ) (stack_call p δ).
  Proof.
    apply (keyword_callbacks (Σ:=Σ) extension_dispatch default_api default_bodies default_strings
      default_signature 7 ptr syms default_increment extension_unary (λ _ _, eq_refl)
      γ default_heap (default_extra γ) δ ltac:(intros w; by exists (global_plain []))
      ltac:(by iIntros (u) "$") default_calls).
    - intros. by apply extension_same_calls.
    - intros k f xs w [Hsel _]%registered_frame. done.
    - exact (default_ready γ).
    - exact tuple_defaults_live.
  Qed.

  Theorem compiled_defaults_safe phase log σ :
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck start (((initial phase,log),σ),None)
      (default_post phase log σ).
  Proof.
    intros Hlink.
    have Hsafe : adequate (Λ:=stack_language p) NotStuck start (((initial phase,log),σ),None)
        (λ out s, s.2 = pending out ∧ stack_graph_exit m graph 10 [3] ((initial phase,log),σ) out s.1).
    { apply (graph_stack_safe p m graph Σ (λ γ, method_resources syms (default_extra γ))
        _ _ _ site_constants).
      - apply default_closed.
      - apply Forall_app. split; first apply site_constants_live.
        constructor; first by exists (global_plain [9;11]).
        constructor; [by exists (stored_function (initial phase))|done].
      - by iIntros (γ) "H _ Hcap"; iFrame.
      - intros Hinv γ δ. apply compiled_default_link. }
    destruct Hsafe as [Hdone Hsteps]. constructor; last done.
    intros rest [[u τ] e] r Hrun.
    destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
    destruct (proj1 (default_history ptr syms phase log σ Hlink) _ _ _ Hcall)
      as [-> [-> Hp]].
    have Hsame : phase ≠ None -> τ = σ.
    { apply (default_history_prefix ptr syms phase log σ) in Hcall.
      destruct phase as [[|]|]; naive_solver. }
    unfold default_post. cbn [fst snd]. split; first done. split; first done.
    split; first done. split; first done. split; first done. split; first done.
    split; first done. by apply tuple_stored.
  Qed.

  Theorem compiled_defaults_return phase log σ :
    linked syms σ -> capacity σ (default_frames phase) ->
    ∃ τ, stack_terminates p start (((initial phase,log),σ),None)
      (output_default phase) ((final_default phase,default_log phase log),τ) ∧ preserved σ τ.
  Proof.
    intros Hlink Hspace.
    destruct (proj2 (default_history ptr syms phase log σ Hlink) Hspace) as (τ & Hrun & Hp).
    exists τ. by rewrite call_termination.
  Qed.
End Example.

(* One native call on success, and no change to C memory on either
   exception. A capacity witness accompanies the partial-correctness proof. *)
Theorem compiled_defaults_verified phase :
  let p := compiled_defaults handles symbols_here in
  (∃ τ, stack_terminates p start (((initial phase,[]),initial_c),None)
    (output_default phase) ((final_default phase,default_log phase []),τ) ∧
    preserved initial_c τ) ∧
  adequate (Λ:=stack_language p) NotStuck start (((initial phase,[]),initial_c),None)
    (default_post phase [] initial_c).
Proof.
  split.
  - apply (compiled_defaults_return _ _ _ _ _ methods_linked), empty_capacity.
    by destruct phase; vm_compute.
  - by apply compiled_defaults_safe, methods_linked.
Qed.
