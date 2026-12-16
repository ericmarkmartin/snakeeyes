From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionProduct
  FrameProjection StackWP StackGraph StackProgram ParticipantExtension.
From SnakeEyes.CAPI Require Import NativeMachine NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedWP CallbackProjection
  CallbackGraph ServiceCallbacks.

(* The same generated bodies, fallback and graph contracts support
   different host languages. Only the last premise depends on the
   interpretation of an actual frame, adapter or other service. *)
Section Programs.
  Context {W Id Frame A B Aux : Type}.
  Local Notation world := ((W * Aux) * state)%type.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable source : participant W Id Id Frame A B.
  Variable target : participant world Id Id Frame A B.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation fail := (extended_fallback (Aux:=Aux) fallback).
  Local Notation native := (methods ptr syms retain fail).
  Local Notation p := (mixed choose target native).
  Local Notation m := (stack_semantics p).
  Local Notation high := (stack_semantics (mixed select_entry source (callbacks fallback))).

  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hextension : participant_extension erase service_fixed source target.

  Lemma service_projection :
    projects_calls erase (installed syms) (call high) (call m).
  Proof.
    intros g ys v r t Hrun Hv.
    destruct (project_service_calls select_entry source target fallback ptr syms retain
      Harity Hretain Hextension g ys v r t Hrun Hv) as [Habs Hstable].
    split; first done. by eapply stable_table.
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

  Lemma unavailable_service :
    ⊢ body_spec m runtime (root γ) OtherEntry (stack_body p δ OtherEntry).
  Proof.
    iApply (wp_unavailable choose target ptr (method_entry ptr syms)
      (method_import ptr syms retain) fail δ core (root γ)).
    iApply (graph_fallback γ graph resources m
      (λ f xs, extend_effect (fail f xs)) δ err).
    - intros f xs [[w i] σ] r [[u j] τ] _.
      unfold extended_fallback, extend_effect, reject_call. cbn [fst snd]. naive_solver.
    - intros f xs [w σ] _. apply (unavailable_run choose target ptr
        (method_entry ptr syms) (method_import ptr syms retain) fail). by split; first split.
    - intros v. apply Herr.
    - iIntros (w) "[He %Hlink]". iMod (Hraise with "He") as "He". by iFrame.
  Qed.

  Theorem link_service_callbacks :
    (□ ∀ key, call_spec m runtime (root γ) (stack_call p δ) -∗
      body_spec m runtime (root γ) (PythonFrame key) (stack_body p δ (PythonFrame key))) -∗
    call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    iIntros "#Hhost".
    iApply (link_generated_methods choose target ptr syms retain fail δ core (root γ)).
    - intros f xs v k. apply Harity.
    - apply (service_retains select_entry source target fallback ptr syms retain
        Harity Hretain Hextension).
    - iApply linked_table.
    - iApply increment_reference. done.
    - done.
    - iApply unavailable_service.
  Qed.
End Programs.
