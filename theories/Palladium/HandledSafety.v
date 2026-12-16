From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors State ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Reference ExceptionStack State.
From SnakeEyes.Palladium Require Import Language Binding HandlerAssets SequentialWP
  Phases PhaseWP PhaseRuns PrimitiveJob StageJob.
From SnakeEyes.Runtime Require Import Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Interop.
From SnakeEyes.Palladium Require Import ExpressionTransition StackWP StackRuns StackGraph
  SavedGlobalModel HandledRead HandledTask HandledProgram NativeFrame.

Local Open Scope nat_scope.
Definition inspect_resources W : gFunctors :=
  #[invΣ; objectsΣ nat; ghost_varΣ (machine_state W nat); handlersΣ nat].

Section Realize.
  Context {W : Type}.
  Variable scope : W -> handler_stack nat.
  Variable valid : W -> Prop.
  Variable reader : sequential_job (machine_state W nat) (option nat).
  Local Notation p := (inspect_program reader).
  Local Notation m := (stack_semantics p).
  Local Notation heap := (λ _ : W,inspect_heap).
  Local Notation Σ := (inspect_resources W).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Local Notation rest γ := (read_resources γ scope (λ w _,extra w)).
  Local Notation core γ := (graph_runtime heap γ id (rest γ)).
  Local Notation getter δ := (job_binding δ (λ _ : unit,reader)).
  Local Notation raw w := (visible_handler (scope w)).

  Hypothesis Hstep : ∀ w, valid w -> ∀ x u, job_finishes reader (w,None) x (u,None) <->
    x = raw w ∧ u = w.
  Hypothesis Hreader : ∀ `{!invGS Σ} γ δ, ⊢ read_handled_spec γ scope
    (physical δ (core γ)) (getter δ).

  (* Supply either a runtime primitive or a small-step implementation
     of the nullable getter. Each caller needs independent roots for
     its argument, the frame itself and every live handled slot. *)
  Theorem inspect_safe w f :
    valid w -> Forall (live inspect_heap) (handled_ids (scope w)) -> live inspect_heap f ->
    adequate (Λ:=stack_language p) NotStuck (Dispatching 53 [f] []) (w,None)
      (λ r σ, r = inspect_answer f (scope w) ∧ σ = (w,pending r) ∧
        heap_closed inspect_heap ∧ Forall (live inspect_heap) (exit_identity r :: 53 :: [f])).
  Proof.
    intros Hv Hslots Harg.
    enough (adequate (Λ:=stack_language p) NotStuck (Dispatching 53 [f] []) (w,None)
      (λ r σ, σ.2 = pending r ∧ stack_graph_exit m heap 53 [f] w r σ.1)) as Had.
    { destruct Had as [Hdone Hsafe]. constructor; last done.
      intros rest' [u err] r Hrun. destruct (Hdone rest' _ _ Hrun) as (He & Hr & Hclosed & Hlive).
      change (call m 53 [f] w r u) in Hr. apply (inspect_outcome reader _ _ _ (Hstep w Hv))
        in Hr as [-> ->]. cbn [snd] in He. by subst err. }
    apply (graph_stack_safe p m heap Σ (λ γ,rest γ) 53 [f] w (handled_ids (scope w))).
    - apply inspect_closed.
    - apply Forall_app. split; first done. constructor; last by constructor.
      by exists (global_plain [54]).
    - iIntros (γ) "_ _ Hslots".
      iApply (load_handlers γ scope _ w with "Hslots"). done.
    - intros Hinv γ δ.
      iApply (link_job_registry inspect_route inspect_api inspect_frame (inspect_methods reader)
        id γ heap (rest γ) δ inspect_checked).
      iIntros "!>" (key).
      iApply (handled_task_spec inspect_route scope reader 12 inspect_fallback γ δ heap extra valid).
      + by intros v; iIntros "#$".
      + intros v. by exists (global_plain []).
      + intros v Hvalid. by apply (Hstep v Hvalid).
      + intros g xs v _. unfold inspect_fallback. case_bool_decide; by exists (global_plain []).
      + iApply Hreader.
  Qed.
End Realize.

Definition public_reader := read_current_job (id : handler_stack nat -> _).
Definition inspect_public := inspect_program public_reader.

Theorem public_reader_verified s f :
  Forall (live inspect_heap) (handled_ids s) -> live inspect_heap f ->
  stack_terminates inspect_public (Dispatching 53 [f] []) (s,None)
    (inspect_answer f s) s ∧
  adequate (Λ:=stack_language inspect_public) NotStuck (Dispatching 53 [f] []) (s,None)
    (λ r σ, r = inspect_answer f s ∧ σ = (s,pending r) ∧
      heap_closed inspect_heap ∧ Forall (live inspect_heap) (exit_identity r :: 53 :: [f])).
Proof.
  intros Hlive Harg. split.
  - rewrite call_termination. apply (inspect_outcome public_reader s f s); last done.
    intros x u. rewrite read_current_run. naive_solver.
  - apply (inspect_safe id (λ _,True) public_reader); try done.
    + intros w _ x u. rewrite read_current_run. naive_solver.
    + intros Hinv γ δ. apply read_current_wp.
Qed.

(* An empty local slot can expose an outer handler. A concrete
   inner exception shadows it. Rebinding bypasses both reads. *)
Example inspect_visible :
  inspect_answer 52 (Handlers None []) = Returned 12 ∧
  inspect_answer 52 (Handlers None [None;Some 13]) = Returned 13 ∧
  inspect_answer 52 (Handlers (Some 17) [Some 13]) = Returned 17 ∧
  inspect_answer 55 (Handlers (Some 17) [Some 13]) = Returned 6 ∧
  inspect_answer 56 (Handlers (Some 17) [Some 13]) = Raised 13.
Proof. by repeat split. Qed.
