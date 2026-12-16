From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects Interop NativeExamples CallStack
  CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Collection Allocation GraphBootstrap.
From SnakeEyes.Palladium Require Import Language Expression ExpressionFrame FrameSteps FrameBody
  StackWP StackRuns StackGraph StackProgram SortCheck CallbackFrames CallbackFrameSafety
  CallbackSubstitution RoutedAnalysis.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  NormalizedCallbacks NormalizedSafety.

(* The source caller may use effectful getters, global reads or
   scalar operations in addition to calls. Its source typing proof
   only sees the original runtime. The installed selection rule and
   normalized operand stack live entirely on the implementation side. *)
Section Compilation.
  Context {W Frame Aux : Type} `{Countable Id}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable err : Id.
  Variable code : callback -> Id.
  Variable enabled : PythonCallbacks.policy W Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Local Notation fail := (reject_call (W:=W) err).
  Local Notation high := (stack_semantics (stack_program choose api bodies err)).
  Local Notation route := (PythonCallbacks.select choose enabled).
  Local Notation frames := (PythonCallbacks.extend bodies code).
  Local Notation direct := (generated_methods route api frames fail ptr syms retain).
  Local Notation p := (normalized_methods route api frames err ptr syms retain).
  Local Notation start f xs := (Dispatching f xs []).

  Hypothesis Hunary : ∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hanalyzed : ∀ f xs w key, choose f xs w = PythonFrame key ->
    is_Some (analyze_frame (bodies key) (length xs)).
  Local Notation unary := (callback_arity choose enabled Hunary).
  Local Notation typed := (proj2 (inserted_analysis choose bodies code enabled) Hanalyzed).

  Theorem policy_realization f xs w out t :
    call high f xs w out t ->
    ∃ n, ∀ i σ, linked syms σ -> capacity σ n ->
      ∃ j τ, stack_terminates p (start f xs) (((w,i),σ),None) out ((t,j),τ) ∧ preserved σ τ.
  Proof.
    intros Hr. apply (normalized_realization route api frames err ptr syms retain
      unary Hretain typed f xs w out t).
    exact (proj2 (PythonCallbacks.equivalent choose api bodies fail code enabled f xs w out t) Hr).
  Qed.

  Variable heap : W -> object_heap Id.
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hcode : ∀ tag f x w, choose f [x] w = NativeEntry tag ->
    enabled tag f x w = true -> live (heap w) (code tag).
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state ((W * Aux) * state) Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Hypothesis Hraise : ∀ γ w, extra γ w None ==∗ extra γ w (Some err).
  Hypothesis Hsource : ∀ γ key f xs w, choose f xs w = PythonFrame key ->
    stack_frame_ready (replace_calls api (call high)) bodies high γ heap (extra γ) key f xs w.

  Theorem policy_open_safe f xs w reserve i σ :
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ f :: xs) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    linked syms σ ->
    adequate (Λ:=stack_language p) NotStuck (start f xs) (((w,i),σ),None)
      (λ r s, s.2 = pending r ∧ preserved σ s.1.2 ∧
        call (stack_semantics direct) f xs ((w,i),σ) r s.1 ∧
        stack_graph_exit high heap f xs w r (erase s.1)).
  Proof.
    intros Hclosed Hlive Hinit Hlink.
    destruct (normalized_adequate route api frames err ptr syms retain heap
      unary Hretain Herr typed Σ extra Hraise
      (λ γ, substitute_frame choose api bodies err code enabled γ heap (extra γ) Hcode (Hsource γ))
      f xs w reserve i σ Hclosed Hlive Hinit Hlink) as [Hdone Hsteps].
    constructor; last done. intros rest s r Hrun.
    destruct (Hdone rest s r Hrun) as (He & Hp & Hcall & Hpublic & Hg & Hroots).
    split; first done. split; first done. split; first done.
    split; last done. exact (proj1 (PythonCallbacks.equivalent choose api bodies fail
      code enabled f xs w r (erase s.1)) Hpublic).
  Qed.
End Compilation.
