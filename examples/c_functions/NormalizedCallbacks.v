From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody FrameProducts StackWP StackGraph StackProgram SortCheck
  InvocationContracts BlockControl Normalize NormalizeRuns NormalizeProjection.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph.

Section Programs.
  Context `{EqDecision Name} {W Frame Aux Id : Type}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation python := (block_participant lifted (λ k, normalize_body (bodies k))).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation base := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation high := (stack_semantics (abstract_methods select_entry api bodies fallback)).
  Local Notation direct := (stack_semantics base).
  Definition normalized_methods := mixed choose python native.
  Local Notation p := normalized_methods.
  Local Notation m := (stack_semantics p).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hchecked : ∀ f xs w k, select_entry f xs w = PythonFrame k ->
    is_Some (analyze_frame (bodies k) (length xs)).

  (* The private C memory, allocation history and retained references
     are part of these worlds and agree on every completed execution. *)
  Theorem normalized_methods_agree f xs v out t :
    call m f xs v out t <-> call direct f xs v out t.
  Proof.
    apply (normalized_calls lifted bodies choose native); intros g ys u k Hsel.
    by apply (Hchecked g ys (erase u)).
  Qed.

  Lemma normalized_retains : retains_frame choose python ptr syms retain fail.
  Proof.
    intros x σ a b hs w r u mid Hlink Hslots Hcall.
    apply (nested_slots select_entry api bodies fallback ptr syms retain Harity Hretain
      x σ a b hs w r u mid Hlink Hslots).
    by apply normalized_methods_agree.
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

  Lemma normalized_missing :
    ⊢ body_spec m runtime (root γ) OtherEntry (stack_body p δ OtherEntry).
  Proof.
    iApply (wp_unavailable choose python ptr (method_entry ptr syms)
      (method_import ptr syms retain) fail δ core (root γ)).
    iApply (graph_fallback γ graph resources m
      (λ f xs, extend_effect (fail f xs)) δ err).
    - intros f xs [[w i] σ] r [[u j] τ] _.
      unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
    - intros f xs [w σ] _. apply (unavailable_run choose python ptr
        (method_entry ptr syms) (method_import ptr syms retain) fail). by split; first split.
    - intros v. apply Herr.
    - iIntros (w) "[He %Hlink]". iMod (Hraise with "He") as "He". by iFrame.
  Qed.

  (* Prove each Python frame at the public world. A-normalization,
     installed methods, native retention and C memory remain private. *)
  Theorem normalized_callbacks :
    (∀ key f xs w, select_entry f xs w = PythonFrame key ->
      stack_frame_ready (replace_calls api (call high)) bodies high γ heap extra key f xs w) ->
    ⊢ call_spec direct runtime (root γ) (stack_call p δ).
  Proof.
    intros Hready. iApply (refine_call_spec direct m).
    { intros f xs v out t. by apply normalized_methods_agree. }
    iApply (link_generated_methods choose python ptr syms retain fail δ core (root γ)).
    - intros f xs v k. apply Harity.
    - apply normalized_retains.
    - iApply linked_table.
    - iApply increment_reference. done.
    - iApply (normalized_projection erase (installed syms) choose lifted bodies native high
        (λ f xs v, Hchecked f xs (erase v)) γ heap extra (λ v _, ⌜installed syms v⌝%I) δ (replace_calls api (call high))
        (λ v t, v.1.2 = t.1.2 ∧ v.2 = t.2)).
      + apply projection_double.
        * by intros a b _ Hab; rewrite /installed Hab.
        * intros g ys u r t Hrun Hlink.
          destruct (project_calls select_entry api bodies fallback ptr syms retain
             Harity Hretain _ _ _ _ _ Hrun Hlink) as [Habstract Hstable].
          split; first done. by eapply stable_table.
      + by intros v t e Hv Ht _; iIntros "_"; iModIntro.
      + by iIntros (v) "$".
      + intros k f xs v Hsel _. by apply Hready.
    - iApply normalized_missing.
  Qed.
End Programs.
