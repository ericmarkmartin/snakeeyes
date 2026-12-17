From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody FrameProducts StackWP StackGraph StackProgram ParticipantSum
  MemberRuns ProjectedMember ParticipantExtension TailService TailGraph TailExtension.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink.

Section Programs.
  Context `{EqDecision Name} {W L Service Aux Id : Type}.
  Variable select_entry : Id -> list Id -> W -> destination (L + Service) callback.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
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
  Local Notation source := (participant_sum (frame_participant api bodies) (tail_service plan)).
  Local Notation extended := (λ v : world, plan (erase v)).
  Local Notation frames := (frame_participant lifted bodies).
  Local Notation requests := (tail_service extended).
  Local Notation target := (participant_sum frames requests).
  Local Notation native := (methods ptr syms retain fail).
  Definition generated_frame_host := mixed choose target native.
  Local Notation p := generated_frame_host.
  Local Notation m := (stack_semantics p).
  Local Notation high := (stack_semantics (mixed select_entry source (callbacks fallback))).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma frame_host_layers : participant_extension erase service_fixed source target.
  Proof.
    apply extension_members.
    - exact (extension_layers _ _ _ _ (extension_frame Aux api bodies)
        _ _ _ (extension_frame state (extend_expression Aux api) bodies)).
    - pose mid := (λ v : W * Aux, plan v.1).
      exact (extension_layers _ _ _ _ (extension_tail plan mid (λ _ _ _, eq_refl))
        _ _ _ (extension_tail mid extended (λ _ _ _, eq_refl))).
  Qed.

  Theorem project_frame_host f xs v out t :
    call m f xs v out t -> installed syms v ->
    call high f xs (erase v) out (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain frame_host_layers).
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

  (* Keep frames linked against the public dispatcher. A private call
     may edit memory or retain objects while another host participant
     has the suspended caller's operand stack. *)
  Theorem frame_host_callbacks :
    (∀ key f xs w, select_entry f xs w = PythonFrame (inl key) ->
      stack_frame_ready (replace_calls api (call high)) (λ _, bodies key) high
        γ heap extra (inl key) f xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hready.
    iApply (link_service_callbacks select_entry source target err ptr syms retain
      Harity Hretain frame_host_layers γ heap extra δ Herr Hraise).
    iIntros "!>" ([key|key]) "#Hcalls".
    - iApply (project_open_member erase (installed syms)
        (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2) (replace_calls api (call high)) lifted
        bodies high target (left_member frames requests) choose native γ heap extra
        (λ v _, ⌜installed syms v⌝%I) δ key (inl key) with "Hcalls").
      + apply projection_double.
        * by intros v t _ Hvt; rewrite /installed Hvt.
        * exact (service_projection select_entry source target err ptr syms retain
            Harity Hretain frame_host_layers).
      + by iIntros (v) "$".
      + by intros v t e Hv Ht _; iIntros "_"; iModIntro.
      + intros f xs v Hsel _. by apply Hready.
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
