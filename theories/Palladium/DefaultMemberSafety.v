From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack
  Participants CallExecution NativeExamples NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP StackRuns
  StackGraph StackProgram StackNative FrameTrace FrameBody InvocationContracts KeywordExpression
  KeywordPack KeywordEntry ParticipantSum MemberReadiness MemberLink ServiceRegistration
  SavedGlobalModel DefaultModel DefaultProgram DefaultResults DefaultTyping DefaultSafety
  DefaultMembers.

Section Proof.
  Context `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state default_world nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation core := (graph_runtime default_heap γ id (default_extra γ)).
  Local Notation runtime := (physical δ core).
  Local Notation hold := (root γ).
  Local Notation invoke := (stack_call extension_program δ).

  Lemma extension_ready key f xs w :
    extension_dispatch f xs w = PythonFrame (inl key) ->
    stack_frame_ready extension_api (λ _, default_bodies key) extension_calls γ default_heap
      (default_extra γ) (inl key) f xs w.
  Proof.
    intros [Hselect _]%registered_frame.
    destruct (analyzed_defaults _ _ _ _ Hselect) as [code Hcode].
    apply (register_checked_frame default_api default_bodies default_members
      (left_member default_python default_adapter) extension_dispatch default_extension γ
      default_calls _ _ _ _ _ _ _ Hcode).
    - intros. by apply extension_same_calls.
    - by apply default_ready.
  Qed.

  Theorem extension_linked : ⊢ call_spec extension_calls runtime hold invoke.
  Proof.
    iApply (link_native_stack extension_calls default_members (reject_call 7) δ core hold).
    - apply executed_echo. apply extension_unary.
    - apply executed_relay. apply extension_unary.
    - by iApply graph_copy_reference.
    - iApply (link_ready_services default_api default_bodies default_strings default_signature
        7 extension_dispatch default_extension γ default_heap (default_extra γ) δ).
      + exact tuple_defaults_live.
      + intros w. by exists (global_plain []).
      + by iIntros (u) "$".
      + apply extension_ready.
    - iApply (graph_fallback γ default_heap (default_extra γ) extension_calls (reject_call 7) δ 7).
      + by intros.
      + intros f xs w Hsel. by apply native_external_run.
      + intros w. by exists (global_plain []).
      + by iIntros (u) "$".
  Qed.

  (* The same caller contract and the same keyword binding as the
     original program, even though the identity frame is now native. *)
  Theorem extension_call_spec : ⊢ call_spec default_calls runtime hold invoke.
  Proof.
    iApply (refine_call_spec default_calls extension_calls).
    - intros. by apply extension_same_calls.
    - by iApply extension_linked.
  Qed.

  Theorem extension_site_spec :
    ⊢ site_spec runtime hold selected_defaults 8 (site_shape call_site) (packed_entry 8 invoke).
  Proof.
    iApply (registered_entry default_calls _ _ _ _ _ actual_defaults); [done|apply registered_site|].
    by iApply extension_call_spec.
  Qed.
End Proof.

Local Notation start := (Dispatching 10 [3] []).
Local Notation initial phase := ((false,phase) : default_world).

Theorem extension_defaults_safe phase :
  adequate (Λ:=stack_language extension_program) NotStuck start (initial phase,None)
    (λ out σ, out = output_default phase ∧ σ = (final_default phase,pending out) ∧
      heap_closed (default_heap σ.1) ∧
      Forall (live (default_heap σ.1)) [exit_identity out;10;3] ∧
      field_at (default_heap σ.1) 3 defaults_key = Some (current_tuple (final_default phase))).
Proof.
  apply (default_client_safe extension_program extension_calls).
  - intros. by apply extension_same_calls.
  - intros Hinv γ δ. apply extension_linked.
Qed.

Theorem extension_defaults_exact phase out u :
  stack_terminates extension_program start (initial phase,None) out u <->
    out = output_default phase ∧ u = final_default phase.
Proof.
  rewrite call_termination extension_same_calls. apply default_outcome.
Qed.
