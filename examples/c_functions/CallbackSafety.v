From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionTransition ExpressionFrame FrameChecked
  StackWP StackRuns StackGraph StackProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CallbackRealization CallbackGraph.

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
  Local Notation p := (generated_methods select_entry api bodies fallback ptr syms retain).
  Local Notation high := (stack_semantics base).
  Local Notation low := (stack_semantics p).
  Local Notation graph := (method_heap (Aux:=Aux) heap).
  Local Notation start f xs := (Dispatching f xs []).
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hcheck : ∀ key f xs w, select_entry f xs w = PythonFrame key ->
    check_frame (bodies key) (length xs) = true ∧
    Forall (live (heap w)) (body_roots (bodies key)).

  Local Definition Σ : gFunctors :=
    #[invΣ; objectsΣ Id; ghost_varΣ (machine_state world Id)].
  Local Definition empty_resources (_ : W) (_ : option Id) : iProp Σ := emp.

  (* For call-only Python frames the entire application proof concerns
     the abstract stack. The conclusion covers every reachable state
     of the stack running the generated methods. *)
  Theorem generated_adequate f xs w i σ :
    heap_closed (heap w) -> Forall (live (heap w)) (f :: xs) -> linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
      (λ r s, s.2 = pending r ∧ preserved σ s.1.2 ∧
        call low f xs ((w,i),σ) r s.1 ∧ stack_graph_exit high heap f xs w r (erase s.1)).
  Proof.
    intros Hclosed Hlive Hlink.
    have Hsafe : adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
        (λ r s, s.2 = pending r ∧ stack_graph_exit low graph f xs ((w,i),σ) r s.1).
    { apply (graph_stack_safe p low graph Σ (λ _, method_resources syms empty_resources)
        f xs ((w,i),σ) []).
      - exact Hclosed.
      - exact Hlive.
      - by iIntros (γ) "_ _ _"; iModIntro.
      - intros Hinv γ δ. apply (generated_checked select_entry api bodies err ptr syms
          retain heap empty_resources γ Harity Hretain δ Herr); last done.
        by iIntros (u) "_"; iModIntro. }
    destruct Hsafe as [Hdone Hsteps]. constructor; last done.
    intros rest s r Hrun. destruct (Hdone rest s r Hrun) as (He & Hcall & Hheap & Hroots).
    destruct (project_calls select_entry api bodies fallback ptr syms retain Harity Hretain
      _ _ _ _ _ Hcall Hlink) as [Hbase Hstable]. done.
  Qed.

  (* A client's proof of a postcondition and a witness of completion
     can both be given before picking handles or a C memory layout.
     The finite space bound is needed only for the witness. *)
  Theorem generated_refinement f xs w (post : api_result Id Id -> W -> Prop) :
    heap_closed (heap w) -> Forall (live (heap w)) (f :: xs) ->
    (∀ r u, call high f xs w r u -> post r u) ->
    (∃ r u, call high f xs w r u) ->
    ∃ depth, ∀ i σ, linked syms σ ->
      adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
        (λ r s, s.2 = pending r ∧ post r (erase s.1) ∧ preserved σ s.1.2 ∧
          heap_closed (graph s.1) ∧ Forall (live (graph s.1)) (exit_identity r :: f :: xs)) ∧
      (capacity σ depth ->
        ∃ r t, stack_terminates p (start f xs) (((w,i),σ),None) r t ∧ post r (erase t)).
  Proof.
    intros Hclosed Hlive Hpost (r & u & Hrun).
    destruct (realize_calls select_entry api bodies fallback ptr syms retain Harity Hretain
      f xs w r u Hrun) as [n Hn].
    exists n. intros i σ Hlink. split.
    - destruct (generated_adequate f xs w i σ Hclosed Hlive Hlink) as [Hdone Hsteps].
      constructor; last done. intros rest s out Hresult.
      destruct (Hdone rest s out Hresult) as (He & Hstable & _ & Hcall & Hheap & Hroots).
      split; first done. split; last done. by apply Hpost.
    - intros Hspace. destruct (Hn i σ Hlink Hspace) as (j & τ & Hout & _).
      exists r,((u,j),τ). split; first by apply call_termination. by apply Hpost.
  Qed.
End Adequacy.
