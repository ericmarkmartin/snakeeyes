From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding ExpressionTransition StackWP
  StackGraph StackRuns StackProgram FlowProgram SavedGlobalModel SavedGlobalProgram
  LazyModel LazyService LazyOutcome LazyGraph LazySupport LazyTyping.

Lemma linked_lazy `{!objectsG Σ nat, !invGS Σ, !ghost_varG Σ (machine_state binding_state nat)}
    take bit γ δ :
  ⊢ call_spec (Σ:=Σ) (lazy_calls take bit)
    (physical δ (graph_runtime lazy_heap γ id (lazy_extra γ))) (root γ)
    (stack_call (lazy_program take bit) δ).
Proof.
  apply (link_flow_stack lazy_dispatch binding_api read_bit (lazy_bodies take bit)
    7 γ lazy_heap (lazy_extra γ) δ).
  - exact lazy_unary.
  - intros w. by exists (global_plain []).
  - by iIntros (w) "$".
  - apply lazy_ready.
Qed.

Local Definition resources : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
Local Notation start y := (Dispatching 10 [2;y] []).

(* No reserve root protects the original picker. A successful fallback
   calls Echo in the changed graph. Exceptions preserve that graph too.
   The second argument can alias the first, a callable or the error. *)
Theorem lazy_safe take bit y w :
  live (lazy_heap w) y ->
  let p := lazy_program take bit in
  let answer := selected_answer take bit y w in
  adequate (Λ:=stack_language p) NotStuck (start y) (w,None)
    (λ out σ, out = answer ∧ σ = (EchoInstalled,pending out) ∧
      heap_closed (lazy_heap σ.1) ∧ field_at (lazy_heap σ.1) 11 target_key = Some 8 ∧
      Forall (live (lazy_heap σ.1)) [exit_identity out;10;2;y]) ∧
  stack_terminates p (start y) (w,None) answer EchoInstalled.
Proof.
  intros Hy p answer. split; last by rewrite call_termination lazy_outcome.
  have H : adequate (Λ:=stack_language p) NotStuck (start y) (w,None)
      (λ r σ, σ.2 = pending r ∧
        stack_graph_exit (lazy_calls take bit) lazy_heap 10 [2;y] w r σ.1).
  { apply (graph_stack_safe p (lazy_calls take bit) lazy_heap resources lazy_extra _ _ _ []).
    - apply lazy_closed.
    - constructor; first by exists (global_plain [9;11]).
      constructor; first by exists global_receiver.
      by constructor.
    - by iIntros (γ) "H _ _"; iFrame.
    - intros Hinv γ δ. apply linked_lazy. }
  destruct H as [Hdone Hsteps]. constructor; last done.
  intros rest [u e] r Hrun. destruct (Hdone rest _ r Hrun) as (He & Hcall & Hheap & Hlive).
  cbn [fst snd] in He,Hcall,Hheap,Hlive.
  apply (lazy_outcome take bit y w) in Hcall as [-> ->]. subst e.
  split; first done. split; first done. split; first done. by split.
Qed.

Corollary lazy_terminates take bit y w :
  live (lazy_heap w) y ->
  stack_terminates (lazy_program take bit) (start y) (w,None)
    (selected_answer take bit y w) EchoInstalled.
Proof. intros Hy. exact (proj2 (lazy_safe take bit y w Hy)). Qed.

Example or_first :
  stack_terminates (lazy_program false true) (start 12) (PickInstalled,None)
    (Returned 2) EchoInstalled.
Proof. apply (lazy_terminates false true 12 PickInstalled). by exists (global_plain []). Qed.

Example or_fallback :
  stack_terminates (lazy_program false false) (start 12) (PickInstalled,None)
    (Returned 12) EchoInstalled.
Proof. apply (lazy_terminates false false 12 PickInstalled). by exists (global_plain []). Qed.

Example and_alias :
  stack_terminates (lazy_program true true) (start 2) (PickInstalled,None)
    (Returned 2) EchoInstalled.
Proof. apply (lazy_terminates true true 2 PickInstalled). by exists global_receiver. Qed.

Example error_as_operand :
  stack_terminates (lazy_program true true) (start 7) (PickInstalled,None)
    (Returned 7) EchoInstalled.
Proof. apply (lazy_terminates true true 7 PickInstalled). by exists (global_plain []). Qed.

Example error_instead :
  stack_terminates (lazy_program true true) (start 7) (PickAndRaise,None)
    (Raised 7) EchoInstalled.
Proof. apply (lazy_terminates true true 7 PickAndRaise). by exists (global_plain []). Qed.

Example changed_arity :
  stack_terminates (lazy_program false true) (start 12) (EchoInstalled,None)
    (Raised 7) EchoInstalled.
Proof. apply (lazy_terminates false true 12 EchoInstalled). by exists (global_plain []). Qed.
