From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  NativeStack CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ExpressionBoundary FrameSteps FrameBody StackWP StackGraph StackProgram
  SavedGlobalModel BoxedModel BoxedHeap BoxedProgram BoxedSupport
  SortCheck SortServices SortTyping SortOperations SortExamples.

Definition use_bodies (_ : unit) := use_body use_boxed.
Definition use_select (f : nat) (xs : list nat) (_ : binding_state)
    : destination unit callback :=
  if bool_decide (f = 10 ∧ length xs = 2) then PythonFrame tt else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.
Definition use_program mode := stack_program use_select (boxed_api mode) use_bodies 7.
Definition use_calls mode := stack_semantics (use_program mode).
Definition use_api mode := replace_calls (boxed_api mode) (call (use_calls mode)).

Lemma use_unary f xs w key :
  use_select f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  unfold use_select. case_bool_decide; first done. case_bool_decide as Hary; last done.
  intros _. destruct xs as [|x [|y ys]]; simpl in *; eauto; naive_solver.
Qed.

Section Check.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable mode : length_mode.

  (* The checker establishes all ordinary stack and call conditions.
     Supply just the bounded measure and integer constructor, regardless
     of the function argument or any aliases on entry. *)
  Lemma use_services f x w :
    services (use_api mode) use_table (body_inputs [f;x]) γ integer_heap
      (private_roots (integer_extra γ)) SharedCalls [] use_code w.
  Proof.
    eapply services_local with (v := ObjectValue f); first done.
    eapply services_local with (v := ObjectValue x); first done.
    eapply services_boxed with (ints := cached_ints).
    - exact (length_scalar γ false mode).
    - done.
    - exact (length_cache γ false mode).
    - intros y after Hboxed. by apply no_services.
  Qed.

  Theorem use_ready key g args w :
    use_select g args w = PythonFrame key ->
    stack_frame_ready (use_api mode) use_bodies (use_calls mode) γ integer_heap
      (integer_extra γ) key g args w.
  Proof.
    unfold use_select. case_bool_decide as H; last by case_bool_decide.
    intros [= <-]. destruct H as [-> Hlen].
    destruct args as [|f [|x [|y ys]]]; try discriminate.
    apply (analyzed_on_stack (boxed_api mode) use_bodies use_select (callbacks (reject_call 7))
      γ integer_heap (integer_extra γ) tt 10 [f;x] w use_code).
    - done.
    - constructor; [by exists (global_plain [16])|constructor].
    - apply use_services.
  Qed.

  Context `{!invGS Σ}.
  Theorem use_link δ :
    ⊢ call_spec (use_calls mode)
      (physical δ (graph_runtime integer_heap γ id (integer_extra γ))) (root γ)
      (stack_call (use_program mode) δ).
  Proof.
    iApply (link_graph_stack use_select (boxed_api mode) use_bodies 7 γ
      integer_heap (integer_extra γ) δ).
    - apply use_unary.
    - intros w. by exists (global_plain []).
    - by iIntros (w) "$".
    - apply use_ready.
  Qed.
End Check.

Local Definition resources : gFunctors :=
  #[invΣ;objectsΣ nat;ghost_varΣ (machine_state binding_state nat)].

Theorem use_safe mode f x w :
  live (integer_heap w) f -> live (integer_heap w) x ->
  adequate (Λ:=stack_language (use_program mode)) NotStuck
    (Dispatching 10 [f;x] []) (w,None)
    (λ r σ, σ.2 = pending r ∧ stack_graph_exit (use_calls mode) integer_heap 10 [f;x] w r σ.1).
Proof.
  intros Hf Hx. apply (graph_stack_safe (use_program mode) (use_calls mode)
    integer_heap resources integer_extra _ _ _ integer_reserve).
  - apply integer_closed.
  - constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain []).
    constructor; first by exists (global_plain [9;11]).
    constructor; first done. by constructor.
  - by iIntros (γ) "H _ Hreserve"; iFrame.
  - intros Hinv γ δ. apply use_link.
Qed.
