From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop NativeExamples
  ExceptionStack CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Collection Allocation GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Lockstep Expression ExpressionTransition
  ExpressionFrame StackWP StackProgram FrameBody FrameSteps SortCheck FrameProjection
  SequentialRuns HandlerControl HandlerRuns HandlerSafety HandlerProjection.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackRealization CallbackGraph NormalizedCallbacks RetryBounds.

Section Handler.
  Context `{EqDecision Name} {W Frame Aux : Type} `{Countable Id}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation fallback := (reject_call (W:=W) err).
  Local Notation base := (abstract_methods select_entry api bodies fallback).
  Local Notation direct := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation p := (normalized_methods select_entry api bodies err ptr syms retain).
  Local Notation high := (stack_semantics base).
  Local Notation low := (stack_semantics direct).
  Local Notation valid := (installed (W:=W) (Aux:=Aux) syms).
  Local Notation family := (λ _ : handler_stack Id, p).
  Local Notation inner := (scope_program family).
  Local Notation public := (handled_call (λ _, high)).
  Local Notation concrete := (handled_call (λ _, low)).
  Local Notation seq s h := (handler_sequence inner s (callback_start h)).
  Local Notation start s f xs := (run_scope inner s None (Dispatching f xs [])).

  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hchecked : ∀ f xs w key, select_entry f xs w = PythonFrame key ->
    is_Some (analyze_frame (bodies key) (length xs)).

  Lemma normalized_catch_execution s f xs h v t r u e :
    (∃ n, completes_in (seq s h) n (start s f xs) (v,None) (t,r) (u,e)) <->
      t = s ∧ e = pending r ∧ concrete s f xs h v r u.
  Proof.
    rewrite (handler_execution family s h f xs).
    have Hsame : ∀ t g ys w out after, call (stack_semantics (family t)) g ys w out after <->
        call low g ys w out after.
    { intros scope g ys w out after. by apply normalized_methods_agree. }
    by rewrite (handled_congr _ (λ _, low) Hsame).
  Qed.

  Lemma normalized_catch_projection s h :
    projects_calls erase valid (λ f xs, public s f xs h) (λ f xs, concrete s f xs h).
  Proof.
    apply (projects_handler (λ _,high) erase valid (λ _,low)).
    intros t f xs v r u Hrun Hv.
    destruct (project_calls select_entry api bodies fallback ptr syms retain Harity Hretain
      _ _ _ _ _ Hrun Hv) as [Hpublic Hstable]. split; first done. by eapply stable_table.
  Qed.

  (* Each public terminating path has a concrete realization. The
     two calls execute in sequence, so the larger allocation suffices. *)
  Theorem normalized_catch_realization s f xs h w out u :
    public s f xs h w out u ->
    ∃ depth, ∀ i σ, linked syms σ -> capacity σ depth ->
      ∃ j τ, (∃ n, completes_in (seq s h) n (start s f xs) (((w,i),σ),None) (s,out)
        (((u,j),τ),pending out)) ∧ preserved σ τ.
  Proof.
    have Hreal : ∀ f xs w r u, call high f xs w r u ->
        realizes select_entry api bodies fallback ptr syms retain f xs w r u.
    { by apply realize_calls. }
    intros [(x & -> & Hcall)|(e & mid & Hcall & Hhandle)].
    - destruct (Hreal _ _ _ _ _ Hcall) as [depth Hproof].
      exists depth. intros i σ Hlink Hspace.
      destruct (Hproof i σ Hlink Hspace) as (j & τ & Hrun & Hp).
      exists j,τ.
      split; last done. apply normalized_catch_execution. split; first done.
      split; first done. left. by exists x.
    - destruct (Hreal _ _ _ _ _ Hcall) as [d Hfirst].
      destruct (Hreal _ _ _ _ _ Hhandle) as [k Hsecond].
      exists (Nat.max d k). intros i σ Hlink Hspace.
      destruct (Hfirst i σ Hlink (capacity_down _ _ _ (Nat.le_max_l _ _) Hspace))
        as (l & μ & Hrun & Hp).
      have Hroom := capacity_after _ _ _ Hp (capacity_down _ _ _ (Nat.le_max_r _ _) Hspace).
      destruct (Hsecond l μ (preserved_link syms _ _ Hlink Hp) Hroom) as (j & τ & Hnext & Hq).
      exists j,τ.
      split; last by eapply preserved_trans. apply normalized_catch_execution.
      split; first done. split; first done. right. by exists e,((mid,l),μ).
  Qed.

  Variable heap : W -> object_heap Id.
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Hypothesis Herr : ∀ w, live (heap w) err.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state world Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Hypothesis Hraise : ∀ γ w, extra γ w None ==∗ extra γ w (Some err).
  Hypothesis Hready : ∀ γ key f xs w, select_entry f xs w = PythonFrame key ->
    stack_frame_ready (replace_calls api (call high)) bodies high γ heap (extra γ) key f xs w.

  Theorem normalized_catch_safe s f xs h w reserve i σ :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ handler_inputs s f xs h) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ γ u e, extra γ u (Some e) ==∗ extra γ u None) ->
    linked syms σ ->
    adequate (Λ:=sequential_language (seq s h)) NotStuck (start s f xs) (((w,i),σ),None)
      (λ r t, r.1 = s ∧ t.2 = pending r.2 ∧ valid t.1 ∧
        concrete s f xs h ((w,i),σ) r.2 t.1 ∧ public s f xs h w r.2 (erase t.1) ∧
        heap_closed (graph t.1) ∧ Forall (live (graph t.1))
          (exit_identity r.2 :: handler_inputs s f xs h)).
  Proof.
    intros Hclosed Hlive Hinit Hmove Hlink.
    destruct (graph_handler_safe family (λ _,low) graph s f xs h ((w,i),σ) Σ
      (λ γ,method_resources syms (extra γ)) reserve Hclosed Hlive
      ltac:(iIntros (γ) "H Hd Hr"; iMod (Hinit with "H Hd Hr") as "He"; iModIntro; by iFrame)
      ltac:(iIntros (γ t e) "[He $]"; by iApply (Hmove with "He"))
      ltac:(intros Hinv γ δ scope; apply (normalized_callbacks select_entry api bodies
        err ptr syms retain Harity Hretain Hchecked γ heap (extra γ) δ Herr (Hraise γ) (Hready γ))))
      as [Hdone Hsteps].
    constructor; last done. intros rest t r Hrun.
    destruct (Hdone rest t r Hrun) as (Hs & He & Hcall & Hheap & Hlive').
    destruct (normalized_catch_projection s h _ _ _ _ _ Hcall Hlink) as [Hbase Hvalid]. done.
  Qed.
End Handler.
