From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackGraph StackNative StackProgram
  StackRuns HandlerAssets JobFrame JobFrameWP JobFrameGraph StatementFrame CatchHeap CatchProgram
  ReboundProgram ReboundSafety ReboundRelay.

Local Open Scope nat_scope.

Section Closure.
  Variable suppress : bool.
  Local Notation p := (outer_program suppress).
  Local Notation m := (outer_calls suppress).
  Local Notation jobs := (statement_frame_jobs (closure_code suppress) closure_inputs).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state link_world nat); handlersΣ nat].
  Local Notation empty := (λ _ : link_world,(emp%I : iProp resources)).

  Theorem outer_safe w :
    adequate (Λ:=stack_language p) NotStuck (Dispatching 50 [49] []) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m rebound_heap 50 [49] w out σ.1).
  Proof.
    apply (graph_stack_safe p m rebound_heap resources (λ _ v _,empty v) 50 [49] w []).
    - apply rebound_closed.
    - apply check_roots_exact. by vm_compute.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ.
      apply (link_graph_jobs outer_route jobs statement_reply 13 γ rebound_heap (λ v _,empty v) δ).
      + apply outer_unary.
      + intros v. by exists (linked_record 31 false).
      + by iIntros (v) "$".
      + intros []. apply (statement_task outer_route (closure_code suppress) closure_inputs tt
          closure_fixed closure_scope (λ _, rebound_action suppress)
          rebound_heap γ δ empty (λ _, True)).
        * by intros v; iIntros "$".
        * intros f xs v Hsel _.
          exact (closure_roots f xs v v Hsel).
        * intros f xs v _ _. apply rebound_job_runs.
        * intros f xs v _ _ η. apply rebound_wp.
  Qed.

  Theorem outer_verified :
    stack_terminates p (Dispatching 50 [49] []) (unlinked,None)
      (rebound_answer suppress) unlinked ∧
    adequate (Λ:=stack_language p) NotStuck (Dispatching 50 [49] []) (unlinked,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m rebound_heap 50 [49] unlinked out σ.1).
  Proof. split; [by apply outer_returns|apply outer_safe]. Qed.
End Closure.
