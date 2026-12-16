From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame FrameControl
  FrameChecked FrameSteps FrameBody FrameRedirect StackWP StackGraph StackProgram InvocationContracts
  CallbackFrames CallbackFrameSafety.

(* Preserve an existing semantic proof even when a frame performs
   stateful operations that the call-only checker cannot discharge.
   The new frames need only the unary checker and their code roots. *)
Section Substitution.
  Context {W Frame : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable err : Id.
  Variable code : callback -> Id.
  Variable enabled : PythonCallbacks.policy W Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation dispatch := (PythonCallbacks.select choose enabled).
  Local Notation frames := (PythonCallbacks.extend bodies code).
  Local Notation fail := (reject_call (W:=W) err).
  Local Notation original := (stack_semantics (stack_program choose api bodies err)).
  Local Notation p := (PythonCallbacks.program choose api bodies fail code enabled).
  Local Notation actual := (stack_semantics p).
  Local Notation ready m registry :=
    (stack_frame_ready (replace_calls api (call m)) registry m γ heap extra).

  Hypothesis Hcode : ∀ tag f x w, choose f [x] w = NativeEntry tag ->
    enabled tag f x w = true -> live (heap w) (code tag).
  Hypothesis Hsource : ∀ key f xs w, choose f xs w = PythonFrame key ->
    ready original bodies key f xs w.

  Lemma substitute_frame key f xs w :
    dispatch f xs w = PythonFrame key -> ready actual frames key f xs w.
  Proof.
    destruct key as [label|tag]; intros Hsel.
    - apply PythonCallbacks.existing in Hsel.
      apply (redirect_caller api original bodies dispatch frames (callbacks fail)
        γ heap extra label (inl label) f xs w); [|done|by apply Hsource].
      intros g ys v out t. by apply PythonCallbacks.equivalent.
    - apply PythonCallbacks.inserted in Hsel as (x & -> & Hr & Hen).
      apply (checked_on_stack api γ heap extra dispatch frames (callbacks fail)).
      + by destruct tag.
      + have Hlive := Hcode tag f x w Hr Hen. destruct tag; constructor; done.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation state := (physical δ (graph_runtime heap γ id extra)).

  Theorem link_substitution :
    (∀ f xs w tag, choose f xs w = NativeEntry tag -> ∃ x, xs = [x]) ->
    (∀ v, live (heap v) err) ->
    (∀ v, extra v None ==∗ extra v (Some err)) ->
    ⊢ call_spec actual state (root γ) (stack_call p δ).
  Proof.
    intros Harity Herr Hraise.
    iApply (link_graph_stack dispatch api frames err γ heap extra δ);
      [by apply callback_arity|done|done|exact substitute_frame].
  Qed.

  Theorem substituted_calls :
    (∀ f xs w tag, choose f xs w = NativeEntry tag -> ∃ x, xs = [x]) ->
    (∀ v, live (heap v) err) ->
    (∀ v, extra v None ==∗ extra v (Some err)) ->
    ⊢ call_spec original state (root γ) (stack_call p δ).
  Proof.
    intros Harity Herr Hraise.
    iApply (refine_call_spec original actual state (root γ) (stack_call p δ)).
    - intros f xs w r t. by apply PythonCallbacks.equivalent.
    - by iApply link_substitution.
  Qed.
End Substitution.
