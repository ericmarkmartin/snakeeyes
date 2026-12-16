From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  Interop NativeExamples CallStack Participants CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP StackGraph StackProgram StackRuns
  HandlerAssets Phases PhaseWP JobFrame JobFrameWP JobFrameGraph StatementFrame
  HandledProgram ReadDuringSafety ReaderManager ReaderManagerRuns ReaderManagerSafety CheckedManager CheckedManagerWP ReaderRelay.

Local Open Scope nat_scope.

Section Closure.
  Context {W : Type} `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state W nat)}.
  Variable impl : scope_reader W.
  Variable choice : reading_case.
  Variable registered : W -> bool.
  Variable valid : W -> Prop.
  Variable γ : object_names.
  Variable δ : gname.
  Local Notation heap := (λ _ : W,probe_heap).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Hypothesis Hwp : ∀ s v err Φ, valid v -> token (v,err) -∗
    (token (v,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (impl s) Φ.

  Theorem reading_task :
    ⊢ task_spec (reading_route registered) (reading_jobs impl choice) statement_reply tt δ
      (graph_runtime heap γ id (λ v _,extra v)) (root γ).
  Proof.
    apply (statement_task (reading_route registered) (reading_closure impl choice)
      reading_locals tt reading_fixed reading_scope (reading_action impl choice)
      heap γ δ extra valid).
    - by intros v; iIntros "#Hv"; iFrame "Hv".
    - intros f xs v Hsel _.
      apply reading_selected in Hsel as [-> [-> _]].
      destruct reading_captures as (d & Hd & Hcap). rewrite app_assoc Forall_app. split.
      + exact (capture_roots_live _ _ _ _ _ probe_closed Hd Hcap).
      + apply check_roots_exact. by vm_compute.
    - intros f xs v _ _. unfold reading_jobs, statement_frame_jobs, reading_closure, reading_action.
      destruct choice; [apply probe_runs|by apply tested_runs].
    - intros f xs v _ _ η. unfold reading_closure, reading_action.
      destruct choice as [verdict|mode].
      + apply (probe_wp impl valid γ η δ Hrun Hwp).
      + by apply (tested_wp impl mode valid γ η δ Hrun Hwp).
  Qed.
End Closure.

Section Public.
  Variable choice : reading_case.
  Local Notation p := (public_reading choice).
  Local Notation m := (stack_semantics p).
  Local Notation heap := (λ _ : unit,probe_heap).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state unit nat); handlersΣ nat].
  Local Notation extra := (λ (_ : unit) (_ : option nat),(⌜True⌝%I : iProp resources)).

  Theorem public_reading_safe w :
    adequate (Λ:=stack_language p) NotStuck (Dispatching 69 [68] []) (w,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m heap 69 [68] w out σ.1).
  Proof.
    apply (graph_stack_safe p m heap resources (λ _,extra) 69 [68] w []).
    - apply probe_closed.
    - apply check_roots_exact. by vm_compute.
    - by iIntros (γ) "_ _ _".
    - intros Hinv γ δ.
      apply (link_graph_jobs (reading_route (λ _,true)) (reading_jobs logical_reader choice)
        statement_reply 13 γ heap extra δ).
      + apply reading_unary.
      + intros v. apply live_marker.
      + by iIntros (v) "$".
      + intros []. apply (reading_task logical_reader choice (λ _,true) (λ _,True) γ δ).
        * intros. apply logical_reader_exact.
        * intros. apply logical_reader_wp.
  Qed.

  Theorem public_reading_verified :
    stack_terminates p (Dispatching 69 [68] []) (tt,None) (reading_answer (reading_prediction choice)) tt ∧
    adequate (Λ:=stack_language p) NotStuck (Dispatching 69 [68] []) (tt,None)
      (λ out σ, σ.2 = pending out ∧ stack_graph_exit m heap 69 [68] tt out σ.1).
  Proof. split; [by apply public_reading_effect|apply public_reading_safe]. Qed.
End Public.

Theorem reader_public_safe verdict w :
  let p := reader_public verdict in
  adequate (Λ:=stack_language p) NotStuck (Dispatching 69 [68] []) (w,None)
    (λ out σ, σ.2 = pending out ∧ stack_graph_exit (stack_semantics p)
      (λ _,probe_heap) 69 [68] w out σ.1).
Proof. apply (public_reading_safe (UseService verdict)). Qed.

Theorem reader_public_verified verdict :
  let p := reader_public verdict in
  stack_terminates p (Dispatching 69 [68] []) (tt,None) (reading_answer verdict) tt ∧
  adequate (Λ:=stack_language p) NotStuck (Dispatching 69 [68] []) (tt,None)
    (λ out σ, σ.2 = pending out ∧ stack_graph_exit (stack_semantics p)
      (λ _,probe_heap) 69 [68] tt out σ.1).
Proof. apply (public_reading_verified (UseService verdict)). Qed.
