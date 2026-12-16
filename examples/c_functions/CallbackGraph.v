From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody FrameChecked StackWP StackGraph StackProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection.

Section Graph.
  Context `{EqDecision Name} {W Frame Aux : Type} `{Countable Id, !objectsG Σ Id}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation python := (frame_participant lifted bodies).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation p := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation m := (stack_semantics p).
  Local Notation effective := (replace_calls lifted (call m)).
  Definition method_heap (v : world) := heap (erase v).
  Definition method_resources (v : world) e : iProp Σ := extra (erase v) e ∗ ⌜installed syms v⌝.
  Variable γ : object_names.
  Local Notation core := (graph_runtime method_heap γ id method_resources).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.

  Lemma linked_table : ⊢ method_table syms core.
  Proof.
    iIntros "!>" (w σ e) "[Hs [Hrest %Hlink]]".
    iSplit; first done. iIntros (τ Htable).
    iFrame "Hs Hrest". iPureIntro. change (linked syms σ) in Hlink.
    change (linked syms τ). unfold linked. by rewrite Htable.
  Qed.

  Lemma increment_reference : ⊢ retain_import retain core (root γ).
  Proof.
    iIntros "!>" (x w σ) "Hx [Hstate Hex]".
    iDestruct "Hstate" as (rs) "[Hs _]".
    iMod (root_duplicate with "Hs Hx") as "(Hs & Hx & Hy)".
    rewrite /graph_runtime /method_resources /method_heap /installed /erase /= Hretain.
    iModIntro. iFrame "Hx Hy Hex". iExists _. by iFrame.
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state world Id)}.
  Variable δ : gname.
  Local Notation shared := (physical δ core).
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  Lemma unregistered :
    ⊢ body_spec m shared (root γ) OtherEntry (stack_body p δ OtherEntry).
  Proof.
    iApply (wp_unavailable choose python ptr (method_entry ptr syms)
      (method_import ptr syms retain) fail δ core (root γ)).
    iApply (graph_fallback γ method_heap method_resources m
      (λ f xs, extend_effect (fail f xs)) δ err).
    - intros f xs [[w i] σ] r [[u j] τ] _.
      unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
    - intros f xs [w σ] _. apply (unavailable_run choose python ptr
        (method_entry ptr syms) (method_import ptr syms retain) fail). by split; first split.
    - intros v. apply Herr.
    - iIntros (w) "[He %Hlink]". iMod (Hraise with "He") as "He". by iFrame.
  Qed.

  (* The registry may dispatch recursively. The saved C arguments
     remain valid even when the Python callee enters native code again. *)
  Theorem generated_calls :
    (∀ key f xs v, choose f xs v = PythonFrame key ->
      stack_frame_ready effective bodies m γ method_heap method_resources key f xs v) ->
    ⊢ call_spec m shared (root γ) (stack_call p δ).
  Proof.
    intros Hready.
    iApply (link_generated_methods choose python ptr syms retain fail δ core (root γ)).
    - intros f xs v k. apply Harity.
    - by apply nested_slots.
    - iApply linked_table.
    - iApply increment_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open lifted bodies native m γ method_heap method_resources key δ
        with "Hcalls"). apply Hready.
    - iApply unregistered.
  Qed.

  (* No machine-level premise for checked call-only Python frames. *)
  Corollary generated_checked :
    (∀ key f xs w, select_entry f xs w = PythonFrame key ->
       check_frame (bodies key) (length xs) = true ∧
       Forall (live (heap w)) (body_roots (bodies key))) ->
    ⊢ call_spec m shared (root γ) (stack_call p δ).
  Proof.
    intros Hcheck. apply generated_calls. intros key f xs v Hsel.
    destruct (Hcheck key f xs (erase v) Hsel) as [Hcode Hlive].
    by apply (checked_on_stack lifted γ method_heap method_resources choose bodies native).
  Qed.
End Graph.
