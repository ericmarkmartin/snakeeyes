From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionProduct StackWP StackGraph
  StackProgram Phases PhaseRuns JobFrame JobFrameRuns JobFrameWP.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativePair NativeHistory
  NativeResume NativeCapacity NativeFallback.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackGraph MixedWP.

(* Relay can suspend a real C frame while its Python argument
   runs a structured statement job. The same call through an
   unsupported object raises the fallback exception. *)
Section Frame.
  Context {W Aux Frame R : Type} `{Countable Id}.
  Local Notation V := ((W * Aux) * state)%type.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable jobs : Frame -> Id -> list Id -> sequential_job (V * option Id) R.
  Variable reply : R -> api_result Id Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation python := (job_participant jobs reply).
  Local Notation fallback := (reject_call (W:=(W*Aux)%type) err).
  Local Notation native := (methods ptr syms retain fallback).
  Definition generated_jobs := mixed choose python native.
  Local Notation p := generated_jobs.
  Local Notation m := (stack_semantics p).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].

  (* Only zero-argument Python entries can be reached from the
     native import. Their complete calls must preserve live C
     allocations. Their Python heap effects remain unrestricted. *)
  Definition retains_tasks :=
    ∀ key f w σ answer u τ,
      linked syms σ -> select_entry f [] w.1 = PythonFrame key ->
      job_finishes (jobs key f []) ((w,σ),None) answer ((u,τ),pending (reply answer)) ->
      preserved σ τ.
  Hypothesis Htasks : retains_tasks.

  Lemma fallback_answer f xs v r t :
    enter m OtherEntry f xs v r t <-> r = Raised err ∧ t = v.
  Proof.
    destruct v as [w σ], t as [u τ].
    rewrite (unavailable_run choose python ptr (method_entry ptr syms)
      (method_import ptr syms retain) fallback).
    unfold reject_call. cbn [fst snd]. naive_solver.
  Qed.

  Lemma tasks_preserve x w σ r u τ :
    linked syms σ -> call m x [] (w,σ) r (u,τ) -> preserved σ τ.
  Proof.
    intros Hlink.
    destruct (choose x [] (w,σ)) as [key|k|] eqn:Hsel.
    - rewrite (task_call choose jobs reply native key x [] (w,σ) r (u,τ) Hsel).
      intros (a & Hjob & <-). by eapply Htasks.
    - by destruct (Harity _ _ _ _ Hsel) as (? & ?).
    - rewrite (call_selected m _ _ _ _ Hsel) fallback_answer.
      intros [_ [= _ ->]]. apply preserved_refl.
  Qed.

  Lemma task_retains_frame :
    retains_frame choose python ptr syms retain fallback.
  Proof.
    intros x σ a b hs w r u mid Hlink Hslots Hcall.
    have Hstable := tasks_preserve x w (entry_state σ hs) r u mid Hlink Hcall.
    destruct (resume_pair (method_body syms Relay) _ _ _ _ _ _ _ eq_refl Hslots Hstable)
      as (τ & Hfree & _). by exists τ.
  Qed.

  Context `{!objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms extra).
  Local Notation core := (graph_runtime graph γ id resources).

  Theorem generated_task_calls :
    (∀ x w, (retain x w).1 = w.1) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key, ⊢ task_spec choose jobs reply key δ core (root γ)) ->
    ⊢ call_spec m (physical δ core) (root γ) (stack_call p δ).
  Proof.
    intros Hretain Herr Herror Hready.
    iApply (link_generated_methods choose python ptr syms retain fallback δ core (root γ)).
    - intros f xs v k. apply Harity.
    - apply task_retains_frame.
    - iApply linked_table.
    - iApply increment_reference. exact Hretain.
    - iIntros "!>" (key) "_".
      iApply (task_body choose jobs reply native key δ core (root γ)). iApply Hready.
    - iApply (wp_unavailable choose python ptr (method_entry ptr syms)
        (method_import ptr syms retain) fallback δ core (root γ)).
      iApply (graph_fallback γ graph resources m (λ f xs,extend_effect (fallback f xs)) δ err).
      + intros f xs [w σ] r [u τ] _. unfold extend_effect, reject_call. cbn [fst snd]. naive_solver.
      + intros f xs v _. by apply fallback_answer.
      + intros v. apply Herr.
      + iIntros (v) "[He %Hlink]". iMod (Herror with "He") as "He". by iFrame.
  Qed.
End Frame.
