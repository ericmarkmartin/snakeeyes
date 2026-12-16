From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallStack
  CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language StackWP StackRuns StackGraph StackProgram
  CallbackFrames CallbackSubstitution SavedGlobalModel SavedGlobalGraph SavedGlobalProgram RoutedField RoutedTyping.

Import FieldDispatch.

(* The choice looks at the same namespace that the descriptor updates.
   The caller proof below works unchanged even for a different guard. *)
Definition route_by_namespace (before after : bool) : PythonCallbacks.policy binding_state nat :=
  λ _ _ _ w, match w with EchoInstalled => after | _ => before end.

Lemma implementation_changes :
  let dispatch := PythonCallbacks.select select (route_by_namespace true false) in
  dispatch 8 [2] PickInstalled = PythonFrame (inr Echo) ∧
  dispatch 8 [2] EchoInstalled = NativeEntry Echo.
Proof. done. Qed.

Lemma routed_inputs w :
  Forall (live (binding_heap w)) (6 :: 3 :: inputs).
Proof.
  constructor; first by exists (global_plain []).
  constructor; first by exists (global_plain [4;11]).
  constructor; first by exists (global_plain []).
  constructor; [by exists global_receiver|constructor].
Qed.

Lemma routed_code enabled tag f x w :
  select f [x] w = NativeEntry tag -> enabled tag f x w = true ->
  live (binding_heap w) (code tag).
Proof. intros _ _. by exists (global_plain []). Qed.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].

Section Proof.
  Variable enabled : PythonCallbacks.policy binding_state nat.
  Variable w : binding_state.
  Local Notation p := (routed enabled).
  Local Notation start := (Dispatching 3 inputs []).

  Theorem routed_returns r t :
    stack_terminates p start (w,None) r t <-> r = switch_answer w ∧ t = EchoInstalled.
  Proof.
    rewrite call_termination /routed PythonCallbacks.equivalent. apply FieldDispatch.exact_call.
  Qed.

  Theorem routed_safe :
    adequate (Λ:=stack_language p) NotStuck start (w,None)
      (λ r σ, r = switch_answer w ∧ σ = (EchoInstalled,pending r) ∧
        stack_graph_exit calls binding_heap 3 inputs w r σ.1).
  Proof.
    have Hsafe : adequate (Λ:=stack_language p) NotStuck start (w,None)
        (λ r σ, σ.2 = pending r ∧ stack_graph_exit (stack_semantics p) binding_heap 3 inputs w r σ.1).
    { apply (graph_stack_safe p (stack_semantics p) binding_heap resources routed_extra 3 inputs w [6]).
      - apply binding_closed.
      - apply routed_inputs.
      - by iIntros (γ) "H _ [Hcode _]"; iModIntro; iFrame.
      - intros Hinv γ δ. apply (link_substitution select binding_api bodies 7 code enabled
          γ binding_heap (routed_extra γ) (routed_code enabled) (routed_ready γ) δ).
        + apply unary.
        + intros v. by exists (global_plain []).
        + by iIntros (v) "$". }
    destruct Hsafe as [Hdone Hstep]. constructor; last done.
    intros rest [v e] r Hrun. destruct (Hdone rest _ r Hrun) as [He [Hr Hfinal]].
    rewrite /routed PythonCallbacks.equivalent in Hr.
    destruct (proj1 (FieldDispatch.exact_call w r v) Hr) as [-> ->].
    cbn in He. by subst e.
  Qed.
End Proof.
