From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes ContextManager
  Interop CallExecution Participants.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding HandlerAssets StackWP
  Phases PhaseWP PhaseRuns Expression ExpressionTransition ExpressionFrame FrameControl FrameChecked FrameSteps Segment InlineExpression
  ManagerStack ManagerAssets ManagerSimple ManagerSimpleWP ScopeLoan
  StatementSlots Statements StatementRuns WithTailWP StatementRaise StatementRaiseWP StatementCheck StatementGraph StatementLink
  JobFrame NativeFrame HandledRead HandledTask HandledProgram.

Local Open Scope nat_scope.

Section Verified.
  Context {W Frame : Type} `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state W nat)}.
  Variable impl : scope_reader W.
  Variable valid : W -> Prop.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap nat.
  Variable select : handler_stack nat -> nat -> list nat -> W -> destination Frame (handler_stack nat).
  Variable bodies : Frame -> expression_body string nat.
  Hypothesis Hcheck : ∀ t key f xs w, select t f xs w = PythonFrame key ->
    check_frame (bodies key) (length xs) = true ∧
    Forall (live (heap w)) (body_roots (bodies key)).
  Hypothesis Htag : ∀ t k f xs w, select t f xs w = NativeEntry k -> k = t.
  Hypothesis Hnone : ∀ w, live (heap w) 12.
  Hypothesis Hfallback : ∀ t f xs w, select t f xs w = OtherEntry ->
    live (heap w) (exit_identity (inspect_fallback f xs)).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Local Notation loan := (visible_scope γ η extra).
  Local Notation service t := (graph_runtime heap γ id (λ v _,loan t v)).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Local Notation python := (frame_participant (W:=W) inspect_api bodies).
  Local Notation native := (job_participant (methods_by_key impl) id).
  Local Notation p := (λ s,mixed (select s) python native).
  Local Notation m t := (stack_semantics (p t)).
  Hypothesis Hrun : ∀ w, valid w -> exact_reads impl w.
  Hypothesis Hwp : ∀ t w err Φ, valid w -> token (w,err) -∗
    (token (w,err) -∗ Φ (visible_handler t)) -∗ job_wp δ (impl t) Φ.

  Lemma observed_valid t w : loan t w -∗ ⌜valid w⌝ ∗ loan t w.
  Proof. by iIntros "[#Hv Hs]"; iFrame "Hv Hs". Qed.

  (* The selected native job uses the scope lent by the currently
     running statement. There is no independent handler snapshot. *)
  Theorem reader_registry t :
    ⊢ call_spec (m t) (physical δ (service t)) (root γ) (stack_call (p t) δ).
  Proof.
    iApply (link_job_registry (select t) inspect_api bodies (methods_by_key impl)
      id γ heap (λ v _,loan t v) δ (Hcheck t)).
    iIntros "!>" (key).
    iApply (handled_selected_spec (select t) (λ _,t) (impl t) 12 inspect_fallback
      γ δ heap (loan t) valid (methods_by_key impl) (observed_valid t)).
    - exact Hnone.
    - intros v Hv. by apply (Hrun v Hv).
    - apply Hfallback.
    - intros k g xs v Hsel. by rewrite (Htag t _ _ _ _ Hsel).
    - done.
    - iApply (read_stack_wp γ δ (λ _,t) heap (λ v _,loan t v) (impl t) valid).
      + intros v _. apply observed_valid.
      + intros v _. iIntros "[He Hs]". iExists η. iFrame "Hs". iIntros "Hs". by iFrame.
      + apply Hwp.
  Qed.

  Context {Slot : Type}.
  Variable config : manager_services W nat Slot.
  Local Notation calls := (λ t,replace_calls inspect_api (call (m t))).
  Local Notation models := (λ t,stack_context p t config).

  (* Once the reader is linked, the same rule covers any checked
     statement made of calls, locals, constants and case handling.
     Method evidence is required only for the manager profile. *)
  Theorem reader_statement t table identity (names : list string) source code xs w :
    check_parameters table names (length xs) source = Some code ->
    statement_sites code = [] ->
    (∀ s,exit_inputs_ready heap (models s) (none_value config)) ->
    graph (special_methods config) = heap -> no_binding_needed config ->
    (∀ which x u,live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    list_roots γ (fixed_slots identity table) -∗ list_roots γ xs -∗ state t w None -∗
    job_wp δ (statement_stack p t config id table code xs)
      (statement_post (state t) (root γ) (list_roots γ (fixed_slots identity table))
        (evaluate_statement calls models table t names source) xs w).
  Proof.
    intros Hparameters Hsites Hexit Hgraph Hdirect Hmissing Htest.
    iIntros "Hf Hxs Hw".
    iApply (link_statement_at p t config inspect_api python (single_segment inspect_api bodies)
      (λ _,native) table identity γ η δ heap extra names source code xs w _ _ (loan_scope γ η extra)
      select inactive_unavailable with "[] [] [] [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - done.
    - apply (services_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ false); first discriminate.
      + by apply parameters_valid in Hparameters as (_ & _ & H).
      + done.
    - exact Hexit.
    - iApply no_inactive_control.
    - iIntros "!>" (s). iApply reader_registry.
    - iIntros "!>" (s). by iApply stack_lookup_direct.
    - iIntros "!>" (s). by iApply stack_test_direct.
  Qed.
End Verified.
