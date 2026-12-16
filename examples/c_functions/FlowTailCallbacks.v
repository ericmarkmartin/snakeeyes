From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionProduct
  FrameProducts StackWP StackGraph StackProgram ParticipantSum MemberRuns
  ParticipantExtension ParticipantRealization TailService TailGraph TailExtension
  Flow FlowControl FlowBody FlowPrivate.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink FlowCallbacks.

Section Programs.
  Context `{EqDecision Name} {W Frame Service Aux Id : Type}.
  Variable select_entry : Id -> list Id -> W -> destination (Frame + Service) callback.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Variable plan : W -> Service -> list Id -> tail_decision Id Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation source :=
    (participant_sum (flow_participant api boolean bodies) (tail_service plan)).
  Local Notation extended := (λ v : world, plan (erase v)).
  Local Notation frames := (flow_participant lifted boolean bodies).
  Local Notation requests := (tail_service extended).
  Local Notation target := (participant_sum frames requests).
  Local Notation native := (methods ptr syms retain fail).
  Definition generated_host := mixed choose target native.
  Local Notation p := generated_host.
  Local Notation m := (stack_semantics p).
  Local Notation high := (stack_semantics (mixed select_entry source (callbacks fallback))).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma host_layers : participant_extension erase service_fixed source target.
  Proof.
    apply extension_members; first apply flow_layers.
    pose mid := (λ v : W * Aux, plan v.1).
    exact (extension_layers _ _ _ _ (extension_tail plan mid (λ _ _ _, eq_refl))
      _ _ _ (extension_tail mid extended (λ _ _ _, eq_refl))).
  Qed.

  Theorem project_generated_host f xs v out t :
    call m f xs v out t -> installed syms v ->
    call high f xs (erase v) out (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain host_layers).
  Qed.

  Theorem realize_generated_host f xs w out u :
    call high f xs w out u ->
    realizes_effect erase (installed syms) stable service_space (call m f xs) w out u.
  Proof.
    apply (realize_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain host_layers).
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
  Hypothesis Hlive : ∀ k, tail_live heap plan k.
  Hypothesis Hfailure : ∀ w k raw e, plan w k raw = AnswerNow (Raised e) ->
    extra w None ==∗ extra w (Some e).

  (* A runtime participant selects real nested calls from a public
     object graph alongside ordinary frames. The generated native side
     need only handle its own ABI and callback transitions. *)
  Theorem host_callbacks :
    (∀ key f xs w, select_entry f xs w = PythonFrame (inl key) ->
      flow_ready api boolean bodies source select_entry (callbacks fallback) key γ heap extra xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hready.
    iApply (link_service_callbacks select_entry source target err ptr syms retain
      Harity Hretain host_layers γ heap extra δ Herr Hraise).
    iIntros "!>" ([key|key]) "#Hcalls".
    - iApply (installed_flow select_entry source target err ptr syms retain api boolean bodies
        (left_member frames requests) Harity Hretain host_layers γ heap extra δ key with "Hcalls").
      apply Hready.
    - have Hservice : tail_live graph extended key.
      { intros v. apply (Hlive key (erase v)). }
      have Herror : ∀ v raw e, extended v key raw = AnswerNow (Raised e) ->
          resources v None ==∗ resources v (Some e).
      { iIntros (v raw e HerrRoutine) "[He $]". by iApply (Hfailure _ _ _ _ HerrRoutine with "He"). }
      iApply (graph_tail_body extended key γ graph resources Hservice Herror p
        (nested_member (right_member frames requests) (python_member choose target native))
        δ with "Hcalls").
  Qed.
End Programs.
