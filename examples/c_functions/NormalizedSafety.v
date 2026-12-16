From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop NativeExamples CallStack
  CallExecution RetryOnce.
From SnakeEyes.Iris Require Import Ownership RootList Collection Allocation GraphBootstrap Size.
From SnakeEyes.Palladium Require Import Language Expression ExpressionTransition ExpressionFrame FrameChecked
  StackWP StackRuns StackGraph StackProgram FrameBody FrameSteps SortCheck
  FrameProjection SequentialRetry RetryBinding RetryGraph RetryProjection RetryStackRuns.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackRealization CallbackGraph NormalizedCallbacks.

Section Adequacy.
  Context `{EqDecision Name} {W Frame Aux : Type} `{Countable Id}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable heap : W -> object_heap Id.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation base := (abstract_methods select_entry api bodies fallback).
  Local Notation direct := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation p := (normalized_methods select_entry api bodies err ptr syms retain).
  Local Notation high := (stack_semantics base).
  Local Notation low := (stack_semantics direct).
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation start f xs := (Dispatching f xs []).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Herr : ∀ w, live (heap w) err.

  Hypothesis Hchecked : ∀ f xs w key, select_entry f xs w = PythonFrame key ->
    is_Some (analyze_frame (bodies key) (length xs)).
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state world Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Hypothesis Hraise : ∀ γ w, extra γ w None ==∗ extra γ w (Some err).
  Hypothesis Hready : ∀ γ key f xs w, select_entry f xs w = PythonFrame key ->
    stack_frame_ready (replace_calls api (call high)) bodies high γ heap (extra γ) key f xs w.

  (* The frame proof and graph initialization live entirely at the
     source level. The post includes the direct call relation with the
     full private state, for clients tracking allocation and retention. *)
  Theorem normalized_adequate f xs w reserve i σ :
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
      (λ r s, s.2 = pending r ∧ preserved σ s.1.2 ∧
        call low f xs ((w,i),σ) r s.1 ∧ stack_graph_exit high heap f xs w r (erase s.1)).
  Proof.
    intros Hclosed Hlive Hinit Hlink.
    have Hsafe : adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
        (λ r s, s.2 = pending r ∧ stack_graph_exit low graph f xs ((w,i),σ) r s.1).
    { apply (graph_stack_safe p low graph Σ (λ γ, method_resources syms (extra γ))
        f xs ((w,i),σ) reserve).
      - exact Hclosed.
      - exact Hlive.
      - iIntros (γ) "H Hret Hroots".
        iMod (Hinit with "H Hret Hroots") as "Hextra". iModIntro. by iFrame.
      - intros Hinv γ δ.
        apply (normalized_callbacks select_entry api bodies err ptr syms retain
          Harity Hretain Hchecked γ heap (extra γ) δ Herr (Hraise γ) (Hready γ)). }
    destruct Hsafe as [Hdone Hsteps]. constructor; last done.
    intros rest s r Hrun. destruct (Hdone rest s r Hrun) as (He & Hcall & Hheap & Hroots).
    destruct (project_calls select_entry api bodies fallback ptr syms retain Harity Hretain
      _ _ _ _ _ Hcall Hlink) as [Hbase Hstable]. done.
  Qed.

  (* Finite public executions can still be realized after lowering,
     without predicting an allocation history in the public proof. *)
  Theorem normalized_realization f xs w out u :
    call high f xs w out u ->
    ∃ depth, ∀ i σ, linked syms σ -> capacity σ depth ->
      ∃ j τ, stack_terminates p (start f xs) (((w,i),σ),None) out ((u,j),τ) ∧ preserved σ τ.
  Proof.
    intros Hpublic. destruct (realize_calls select_entry api bodies fallback ptr syms retain
      Harity Hretain f xs w out u Hpublic) as [depth Hw].
    exists depth. intros i σ Hlink Hspace.
    destruct (Hw i σ Hlink Hspace) as (j & τ & Hrun & Hstable).
    exists j, τ. split; last done. apply call_termination.
    by apply (normalized_methods_agree select_entry api bodies err ptr syms retain Hchecked).
  Qed.

  Variable release : Id -> W -> W -> Prop.
  Local Notation cleanup := (extend_release (S:=state) (extend_release (S:=Aux) release)).
  Local Notation valid := (installed (W:=W) (Aux:=Aux) syms).
  Local Notation retry f xs := (retry_once (call low f xs) cleanup).
  Local Notation public f xs := (retry_once (call high f xs) release).

  Lemma method_cleanup_projection :
    projects_release erase valid release cleanup.
  Proof.
    apply release_double. by intros a b _ Hsame; rewrite /installed Hsame.
  Qed.

  Lemma method_retry_projection :
    projects_calls erase valid (λ f xs, public f xs) (λ f xs, retry f xs).
  Proof.
    apply projects_retry; first apply method_cleanup_projection.
    intros f xs v r t Hrun Hv.
    destruct (project_calls select_entry api bodies fallback ptr syms retain Harity Hretain
      _ _ _ _ _ Hrun Hv) as [Hbase Hstable]. split; first done. by eapply stable_table.
  Qed.

  Lemma normalized_retry_execution f xs v out t :
    retried_stack p f xs cleanup v out t <-> retry f xs v out t.
  Proof.
    rewrite retried_stack_exact. unfold retry_once, recovered_state.
    by setoid_rewrite (normalized_methods_agree select_entry api bodies err ptr syms
      retain Hchecked).
  Qed.

  (* The host can retry a complete generated call. Cleanup is an
     abstract transition preserving private memory and the retain log.
     Each actual invocation still executes all generated method bodies. *)
  Theorem normalized_handler f xs w reserve i σ :
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ, ⊢ supports_release release (graph_runtime heap γ id (extra γ))) ->
    linked syms σ ->
    adequate (Λ:=retry_language (stack_sequence p) (start f xs) cleanup)
      NotStuck (start_retry (stack_sequence p) (start f xs)) (((w,i),σ),None)
      (λ r s, s.2 = pending r ∧ valid s.1 ∧
        retry f xs ((w,i),σ) r s.1 ∧ public f xs w r (erase s.1) ∧
        heap_closed (graph s.1) ∧ Forall (live (graph s.1)) (exit_identity r :: f :: xs)).
  Proof.
    intros Hclosed Hlive Hinit Hclear Hlink.
    have Hlift : ∀ γ, ⊢ supports_release cleanup
      (graph_runtime graph γ id (method_resources syms (extra γ))).
    { intros γ. iApply (project_release_resources erase valid release cleanup γ heap (extra γ)
        (λ v _, ⌜valid v⌝%I) method_cleanup_projection).
      - by iIntros (v e) "$".
      - by intros e v t _ Ht _; iIntros "_"; iModIntro.
      - by iApply Hclear. }
    destruct (retry_graph_safe p low cleanup graph Σ (λ γ,method_resources syms (extra γ))
      f xs ((w,i),σ) reserve Hclosed Hlive
      ltac:(iIntros (γ) "H Hd Hr"; iMod (Hinit with "H Hd Hr") as "He"; iModIntro; by iFrame)
      Hlift ltac:(intros Hinv γ δ; apply (normalized_callbacks select_entry api bodies
        err ptr syms retain Harity Hretain Hchecked γ heap (extra γ) δ Herr (Hraise γ) (Hready γ))))
      as [Hdone Hsteps].
    constructor; last done. intros rest s r Hrun.
    destruct (Hdone rest s r Hrun) as (He & Hcall & Hheap & Hlive').
    destruct (method_retry_projection _ _ _ _ _ Hcall Hlink) as [Hbase Hvalid]. done.
  Qed.
End Adequacy.
