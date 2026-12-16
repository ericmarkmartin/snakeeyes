From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionProduct
  StackWP StackGraph StackProgram ParticipantSum MemberRuns ParticipantExtension
  ParticipantRealization TailService TailGraph TailExtension DescriptorGraph
  RetryBinding RetryProjection FallbackGraph FallbackExtension
  SavedGlobalModel GetterHeap GetterProgram HookStackGraph HookStackModel HookStackProgram HookStackPath
  HookStackTyping HookStackLink PublicBinding HookStackContract.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink FlowCallbacks.

Local Open Scope nat_scope.

Definition hook_memory (Aux : Type) := ((hook_state * Aux) * state)%type.
Definition hook_plan {Aux} (v : hook_memory Aux) := via_descriptor (erase v).
Definition hook_capture {Aux} (v : hook_memory Aux) := via_hooks (erase v).
Definition hook_cleanup {Aux} :=
  extend_release (S:=state) (extend_release (S:=Aux) clear_hook).
Definition hook_lift (Aux : Type) := extended_api (Aux:=Aux) hooked_api.
Definition hook_host (Aux : Type) accept :=
  routed_host (hook_lift Aux) hook_plan hook_capture (catches_hook accept) hook_cleanup.

Section Programs.
  Context {Aux : Type}.
  Variable accept : bool.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable retain : nat -> hook_state * Aux -> hook_state * Aux.
  Local Notation world := (hook_memory Aux).
  Local Notation fallback := (reject_call (W:=hook_state) 31).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (hook_lift Aux).
  Local Notation choose := (method_select (Aux:=Aux) hook_dispatch).
  Local Notation source := (hooked_host accept).
  Local Notation target := (hook_host Aux accept).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation matches := (catches_hook accept).
  Definition compiled_hooks := mixed choose target native.
  Local Notation p := compiled_hooks.
  Local Notation m := (stack_semantics p).
  Local Notation high := (hooked_semantics accept).
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma hook_layers : participant_extension erase service_fixed source target.
  Proof.
    apply extension_members; first apply flow_layers.
    apply extension_members; first apply flow_layers.
    apply extension_members.
    - pose mid := (λ v : hook_state * Aux, via_descriptor v.1).
      exact (extension_layers _ _ _ _ (extension_tail via_descriptor mid (λ _ _ _, eq_refl))
        _ _ _ (extension_tail mid hook_plan (λ _ _ _, eq_refl))).
    - pose mid := (λ v : hook_state * Aux, via_hooks v.1).
      exact (extension_layers _ _ _ _
        (extension_fallback via_hooks mid matches clear_hook (λ _ _ _, eq_refl))
        _ _ _ (extension_fallback mid hook_capture matches (extend_release clear_hook)
          (λ _ _ _, eq_refl))).
  Qed.

  Theorem project_hook_calls f xs v out t :
    call m f xs v out t -> installed syms v ->
    call high f xs (erase v) out (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls hook_dispatch source target fallback ptr syms retain
      hook_unary Hretain hook_layers).
  Qed.

  Theorem realize_hook_calls f xs w out u :
    call high f xs w out u ->
    realizes_effect erase (installed syms) stable service_space (call m f xs) w out u.
  Proof.
    apply (realize_service_calls hook_dispatch source target fallback ptr syms retain
      hook_unary Hretain hook_layers).
  Qed.

  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state world nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation graph := (method_heap (Aux:=Aux) hooked_heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms (hook_extra γ)).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).
  Local Notation part := (python_member choose target native).
  Local Notation frame_slot := (caller_slot lifted hook_plan hook_capture matches hook_cleanup).
  Local Notation apply_slot := (backup_member lifted hook_plan hook_capture matches hook_cleanup).
  Local Notation plain := (plain_slot lifted hook_plan hook_capture matches hook_cleanup).
  Local Notation custom := (hook_slot lifted hook_plan hook_capture matches hook_cleanup).

  Lemma hook_cleanup_supported :
    ⊢ supports_release hook_cleanup (graph_runtime graph γ id resources).
  Proof.
    iApply (project_release_resources erase (installed syms) clear_hook hook_cleanup γ
      hooked_heap (hook_extra γ) (λ v _, ⌜installed syms v⌝%I) with "[]").
    - apply release_double. by intros a b _ Hab; rewrite /installed Hab.
    - by iIntros (v e) "$".
    - by iIntros (e v t Hv Ht _) "_"; iModIntro.
    - iApply hook_release.
  Qed.

  (* A saved fallback can call generated code after its last incoming
     edge has been removed. The lookups and the clearing protocol run
     in the same world as the native participant. *)
  Theorem hook_callbacks : ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    iApply (link_service_callbacks hook_dispatch source target 31 ptr syms retain
      hook_unary Hretain hook_layers γ hooked_heap (hook_extra γ) δ).
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - iIntros "!>" ([key|[old|[[]|[]]]]) "#Hcalls".
      + iApply (installed_flow hook_dispatch source target 31 ptr syms retain hooked_api no_bits
          access_bodies frame_slot hook_unary Hretain hook_layers γ hooked_heap (hook_extra γ) δ key
          with "Hcalls"). apply hook_ready.
      + iApply (installed_flow hook_dispatch source target 31 ptr syms retain hooked_api no_bits
          backup_body apply_slot hook_unary Hretain hook_layers γ hooked_heap (hook_extra γ) δ old
          with "Hcalls"). apply backup_ready.
      + have Hlive : tail_live graph hook_plan tt.
        { intros v. apply (descriptor_live hooked_attrs 31 15 hooked_getters).
          intros w. by split; exists (global_plain []). }
        have Herror : ∀ v raw e, hook_plan v tt raw = AnswerNow (Raised e) ->
            resources v None ==∗ resources v (Some e) by iIntros (v raw e _) "$".
        iApply (graph_tail_body hook_plan tt γ graph resources Hlive Herror p
          (nested_member plain part) δ with "Hcalls").
      + have Hlive : fallback_live graph hook_capture tt by intros v; apply hook_pair_live.
        iApply (graph_fallback_body hook_capture tt γ graph resources Hlive matches
          hook_cleanup p (nested_member custom part) δ with "[] Hcalls").
        iApply hook_cleanup_supported.
  Qed.

  (* Public callers use the original attribute contract. The
     existential representation keeps the actual table, memory and
     increment history together, ready to serve the next call. *)
  Definition hook_runtime := public_state erase (installed syms) runtime.

  Theorem public_hook_query fn :
    (fn = 3 ∨ fn = 22) ->
    ⊢ hook_query accept hook_runtime (root γ) (stack_call p δ) fn.
  Proof.
    intros Hfn.
    iApply (projected_query accept erase (installed syms) runtime (root γ) m (stack_call p δ)
      fn Hfn with "[]").
    - exact (service_projection hook_dispatch source target 31 ptr syms retain hook_unary
        Hretain hook_layers).
    - iApply hook_callbacks.
  Qed.
End Programs.
