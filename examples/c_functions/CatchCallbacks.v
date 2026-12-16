From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame ExpressionProduct
  FrameControl FrameSteps FrameBody StackWP StackGraph StackFailure StatementRaise StatementRaiseWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection CallbackGraph.

(* Link the generated native methods with an effectful failure
   service. An unavailable callee can replace the active error and
   install a context edge, even when it never enters C. *)
Section Errors.
  Context `{EqDecision Name} {W Frame Aux : Type} `{Countable Id, !objectsG Σ Id}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fail : inactive_service W Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (extended_fallback (Aux:=Aux) (rejected_call fail)).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation python := (frame_participant lifted bodies).
  Local Notation native := (methods ptr syms retain fallback).
  Local Notation p := (generated_methods select_entry api bodies (rejected_call fail) ptr syms retain).
  Local Notation m := (stack_semantics p).
  Local Notation effective := (replace_calls lifted (call m)).
  Local Notation lowered := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms (λ w (_ : option Id), extra w)).
  Local Notation core := (graph_runtime lowered γ id resources).
  Context `{!invGS Σ, !ghost_varG Σ (machine_state world Id)}.
  Variable δ : gname.
  Local Notation shared := (physical δ core).

  Lemma generated_failure :
    (∀ w, ∃ e u, fail w e u) ->
    inactive_control γ heap extra fail -∗
    body_spec m shared (root γ) OtherEntry (stack_body p δ OtherEntry).
  Proof.
    intros Hprogress. iIntros "#Herror".
    iApply (wp_unavailable choose python ptr (method_entry ptr syms)
      (method_import ptr syms retain) fallback δ core (root γ)).
    iIntros "!>" (f xs [[w log] σ] Hsel) "Hf Hxs [Ht [Hg [He %Hinstalled]]]".
    iExists ((w,log),σ). iFrame "Ht". iSplit.
    { iPureIntro. destruct (Hprogress w) as (e & u & Hfail).
      exists (Raised e),((u,log),σ). split; last done. split; last done. by exists e. }
    iIntros (r [[u l] τ] Hr) "Ht".
    destruct Hr as [[(e & Hfail & ->) Hl] Hτ]. cbn [fst snd] in *. subst l τ.
    iMod ("Herror" with "[//] Hg He") as "[Hg He]".
    iModIntro. iExists ((u,log),σ). iSplit.
    - iPureIntro. apply (unavailable_run choose python ptr
        (method_entry ptr syms) (method_import ptr syms retain) fallback).
      split; last done. split; last done. by exists e.
    - by iFrame.
  Qed.

  Theorem generated_error_calls :
    (∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ x w, (retain x w).1 = w.1) ->
    (∀ w, ∃ e u, fail w e u) ->
    (∀ key f xs v, choose f xs v = PythonFrame key ->
      stack_frame_ready effective bodies m γ lowered resources key f xs v) ->
    inactive_control γ heap extra fail -∗ call_spec m shared (root γ) (stack_call p δ).
  Proof.
    intros Harity Hretain Hprogress Hready. iIntros "#Herror".
    iApply (link_generated_methods choose python ptr syms retain fallback δ core (root γ)).
    - intros f xs v k. apply Harity.
    - by apply nested_slots.
    - iApply linked_table.
    - by iApply increment_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open lifted bodies native m γ lowered resources key δ
        with "Hcalls"). apply Hready.
    - by iApply (generated_failure with "Herror").
  Qed.
End Errors.
