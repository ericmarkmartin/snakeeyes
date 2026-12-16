From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody FrameProducts StackWP StackGraph StackProgram ParameterPlan
  KeywordPack KeywordGraph ParticipantExtension ParticipantRealization KeywordExtension MemberProjection.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks ServiceLink.

Section Programs.
  Context `{EqDecision Name} {W L Aux Id : Type}.
  Variable select_entry : Id -> list Id -> W -> destination (L + option keyword_shape) callback.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation strings := (extend_text state (extend_text Aux tm)).
  Local Notation declaration := (λ v : world, signature (erase v)).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation source := (frame_services api bodies tm signature err).
  Local Notation target := (frame_services lifted bodies strings declaration err).
  Local Notation native := (methods ptr syms retain fail).
  Definition generated_services := mixed choose target native.
  Local Notation p := generated_services.
  Local Notation m := (stack_semantics p).
  Local Notation high := (stack_semantics (mixed select_entry source (callbacks fallback))).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma service_extension : participant_extension erase service_fixed source target.
  Proof.
    exact (extension_layers _ _ _ _ (extension_frame_services Aux api bodies tm signature err)
      _ _ _ (extension_frame_services state (extend_expression Aux api) bodies (extend_text Aux tm)
        (λ v, signature v.1) err)).
  Qed.

  Theorem project_generated_services f xs v out t :
    call m f xs v out t -> installed syms v ->
    call high f xs (erase v) out (erase t) ∧ stable v t.
  Proof.
    apply (project_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain service_extension).
  Qed.

  Theorem realize_generated_services f xs w out u :
    call high f xs w out u ->
    realizes_effect erase (installed syms) stable service_space (call m f xs) w out u.
  Proof.
    apply (realize_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain service_extension).
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state world Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms extra).
  Local Notation core := (graph_runtime graph γ id resources).
  Local Notation runtime := (physical δ core).
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  (* Reuse an earlier frame proof for a different roster of entries.
     The selected Python cases still resolve to their original labels.
     Other cases can use different implementations. *)
  Theorem keyword_callbacks {Other} (original : call_semantics W Id Id L Other) :
    (∀ f xs w out u, call high f xs w out u -> call original f xs w out u) ->
    (∀ key f xs w, select_entry f xs w = PythonFrame (inl key) ->
      resolve original f xs w = PythonFrame key) ->
    (∀ k f xs w, resolve original f xs w = PythonFrame k ->
      stack_frame_ready (replace_calls api (call original)) bodies original γ heap extra k f xs w) ->
    defaults_live heap signature ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hcalls Hsel Hready Hdefaults.
    iApply (link_service_callbacks select_entry source target err ptr syms retain
      Harity Hretain service_extension γ heap extra δ Herr Hraise).
    iApply (project_frame_services erase (installed syms)
        (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2) (replace_calls api (call original))
        lifted bodies original strings declaration err choose native γ heap extra
        (λ v _, ⌜installed syms v⌝%I) δ).
    - apply projection_double.
      + by intros a b _ Hab; rewrite /installed Hab.
      + intros g ys v r t Hrun Hv.
        destruct (project_generated_services _ _ _ _ _ Hrun Hv) as [Habs Hstable].
        split; first by apply Hcalls. by eapply stable_table.
    - intros k f xs v. apply Hsel.
    - exact Hready.
    - intros v. apply Hdefaults.
    - exact Herr.
    - exact Hraise.
    - by iIntros (v) "$".
    - by intros v t e Hv Ht _; iIntros "_"; iModIntro.
    - by intros.
  Qed.
End Programs.
