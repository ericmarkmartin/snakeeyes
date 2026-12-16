From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionProduct
  FrameProducts StackWP StackGraph StackProgram ParticipantSum ParticipantExtension ParticipantRealization
  SegmentMember Flow FlowControl FlowBody FlowPrivate FlowExtension.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink.

(* A Python routine can sit at any label of a larger host. Project
   calls through the actual native entries before importing the
   source routine's readiness proof into the extended world. *)
Section Member.
  Context `{EqDecision Name} {W Frame A B L Aux Id : Type}.
  Local Notation world := ((W * Aux) * state)%type.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable source : participant W Id Id Frame A B.
  Variable target : participant world Id Id Frame A B.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : L -> Flow.routine Name Id.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation p := (mixed choose target native).
  Local Notation m := (stack_semantics p).
  Variable member : participant_embedding (flow_participant lifted boolean bodies) target.
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hext : participant_extension erase service_fixed source target.
  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state world Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms extra).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).

  Lemma installed_flow key :
    let label := PythonFrame (Native:=callback) (member_label member key) in
    (∀ f xs w, select_entry f xs w = label ->
      flow_ready api boolean bodies source select_entry (callbacks fallback) key γ heap extra xs w) ->
    call_spec m runtime (root γ) (stack_call p δ) -∗
    body_spec m runtime (root γ) label (stack_body p δ label).
  Proof.
    intros label Hready.
    iApply (private_flow_body erase (installed syms)
      (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2) api lifted boolean bodies source select_entry
      (callbacks fallback) target choose native γ heap extra (λ v _, ⌜installed syms v⌝%I)
      ltac:(by intros v t e Hv Ht _; iIntros "_"; iModIntro) member δ key).
    - apply projection_double.
      + by intros a b _ Hab; rewrite /installed Hab.
      + exact (service_projection select_entry source target err ptr syms retain
          Harity Hretain Hext).
    - by iIntros (v) "$".
    - intros f xs v Hsel _. by apply (Hready f).
  Qed.
End Member.

Section Programs.
  Context `{EqDecision Name} {W Frame Aux Id : Type}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation source := (flow_participant api boolean bodies).
  Local Notation target := (flow_participant lifted boolean bodies).
  Local Notation native := (methods ptr syms retain fail).
  Definition generated_flow := mixed choose target native.
  Local Notation p := generated_flow.
  Local Notation m := (stack_semantics p).
  Local Notation high := (stack_semantics (mixed select_entry source (callbacks fallback))).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma flow_layers : participant_extension erase service_fixed source target.
  Proof.
    exact (extension_layers _ _ _ _ (extension_flow (S:=Aux) api boolean bodies)
      _ _ _ (extension_flow (S:=state) (extend_expression Aux api) boolean bodies)).
  Qed.

  Theorem project_generated_flow f xs v out t :
    call m f xs v out t -> installed syms v ->
    call high f xs (erase v) out (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain flow_layers).
  Qed.

  Theorem realize_generated_flow f xs w out u :
    call high f xs w out u ->
    realizes_effect erase (installed syms) stable service_space (call m f xs) w out u.
  Proof.
    apply (realize_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain flow_layers).
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state world Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms extra).
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  (* The host proof is exactly the one for the abstract mixed stack.
     The private memory is restored by ordinary steps. Native reentry
     may change it subject to the separate generated-callback proof. *)
  Theorem flow_callbacks :
    (∀ key f xs w, select_entry f xs w = PythonFrame key ->
      flow_ready api boolean bodies source select_entry (callbacks fallback) key γ heap extra xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hready.
    iApply (link_service_callbacks select_entry source target err ptr syms retain
      Harity Hretain flow_layers γ heap extra δ Herr Hraise).
    iIntros "!>" (key) "#Hcalls".
    iApply (installed_flow select_entry source target err ptr syms retain api boolean bodies
      (direct_member target) Harity Hretain flow_layers γ heap extra δ key with "Hcalls").
    apply Hready.
  Qed.
End Programs.
