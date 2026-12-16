From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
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
From SnakeEyes.Iris Require Import ExceptionStack.
From SnakeEyes.Runtime Require Import CheckGraph ExceptionStack.
From SnakeEyes.Palladium Require Import StackRuns HandlerAssets WithTailRuns StatementSlots
  StatementFrame CatchHeap CatchProgram ReboundProgram ReboundRelay ReboundRelaySafety.
From SnakeEyes.Examples.CFunctions Require Import TaskCallbacks CallbackBounds GetterHistory
  ReboundBinding ReboundHistory.

Local Open Scope nat_scope.

Section Program.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable suppress : bool.
  Definition generated_closure (_ : unit) (_ : nat) := rebound_generated ptr syms suppress.
  Definition closure_jobs := statement_frame_jobs generated_closure closure_inputs.
  Definition nested_manager := generated_jobs outer_route closure_jobs statement_reply
    13 ptr syms log_hold.
  Local Notation p := nested_manager.
  Local Notation m := (stack_semantics p).
  Local Notation choose := (method_select (Aux:=list nat) (W:=link_world) outer_route).
  Local Notation python := (job_participant closure_jobs statement_reply).
  Local Notation fail := (reject_call (W:=(link_world * list nat)%type) 13).
  Local Notation native := (methods ptr syms log_hold fail).
  Local Notation history_at := (rebound_history ptr syms suppress).

  Lemma handler_preserved :
    retains_tasks outer_route closure_jobs statement_reply syms.
  Proof.
    intros [] f [w log] σ answer u τ Hlink _ Hrun.
    apply (rebound_generated_runs ptr syms suppress ((w,log),σ)) in Hrun as
      (v & Haction & [= <-]).
    exact (proj2 (proj2 (proj1 (history_at w log σ Hlink) _ _ _ Haction))).
  Qed.

  (* The Python closure can produce a result while using the same
     C machine and native table as a suspended Relay. Its nested C
     invocations run one at a time and require room for one pair. *)
  Lemma handler_bound w log :
    call_bound syms (call m 49 []) (w,log) 1
      (rebound_answer suppress) (w,rebound_log suppress log).
  Proof.
    intros σ Hlink.
    have Hcall := task_call choose closure_jobs statement_reply native tt 49 [] ((w,log),σ).
    destruct (history_at w log σ Hlink) as [Hall Hroom].
    split.
    - intros r u τ Hrun. apply (Hcall _ _ eq_refl) in Hrun as (answer & Hfinish & <-).
      apply (rebound_generated_runs ptr syms suppress ((w,log),σ)) in Hfinish as
        (v & Haction & [= <-]).
      by destruct (Hall _ _ _ Haction) as [-> Hrest].
    - intros Hspace. destruct (Hroom Hspace) as (τ & Haction & Hpres).
      exists τ. split; last done. apply (Hcall _ _ eq_refl).
      exists (rebound_result suppress). split; last done.
      apply (rebound_generated_runs ptr syms suppress ((w,log),σ)).
      by exists ((w,rebound_log suppress log),τ).
  Qed.

  Theorem nested_manager_bound w log :
    call_bound syms (call m 50 [49]) (w,log) 2
      (rebound_answer suppress) (w,rebound_log suppress log).
  Proof.
    apply (bound_relay choose python ptr syms log_hold fail); first done.
    apply handler_bound.
  Qed.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat), !invGS Σ,
    !ghost_varG Σ (machine_state rebound_memory nat)}.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation extra := (λ (_ : link_world) (_ : option nat),(emp%I : iProp Σ)).
  Local Notation lower := (method_resources (Aux:=list nat) syms extra).
  Local Notation core := (graph_runtime rebound_public γ id lower).

  Theorem nested_manager_calls :
    ⊢ call_spec m (physical δ core) (root γ) (stack_call p δ).
  Proof.
    apply (generated_task_calls outer_route closure_jobs statement_reply 13 ptr syms log_hold
      outer_unary handler_preserved γ δ rebound_heap extra).
    - by intros.
    - intros u. by exists (linked_record 31 false).
    - by iIntros (w) "$".
    - intros []. apply (statement_task choose generated_closure closure_inputs tt
        closure_fixed closure_scope (λ _,rebound_concrete ptr syms suppress)
        rebound_public γ δ (rebound_resources syms) (installed syms)).
      + intros v. by iIntros "[$ %H]".
      + intros f xs v Hsel _. exact (closure_roots f xs (erase v) (erase v) Hsel).
      + intros f xs v _ _. exact (rebound_generated_runs ptr syms suppress v).
      + intros f xs v _ Hv η. exact (rebound_generated_wp ptr syms suppress γ η δ v Hv).
  Qed.
End Program.
