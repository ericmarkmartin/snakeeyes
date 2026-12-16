From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack ContextManager
  Interop CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Interop ExceptionStack
  ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP StackWP Phases PhaseWP
  Expression ExpressionMachine ExpressionFrame ExpressionFrameRoots ExpressionOwnership
  ExpressionBoundary FrameControl FrameSteps SortServices HandlerAssets ManagerAssets
  ManagerControl ManagerStack Segment InlineExpression WithSource WithCheck WithProgram InlineWP WithTransfer WithWP.
From SnakeEyes.Runtime Require Import Attributes.
From SnakeEyes.Palladium Require Import ManagerCalls ManagerExit ManagerCleanup
  ManagerSimple ManagerSimpleWP WithTyping.
From SnakeEyes.Palladium Require Import StatementSlots WithTail WithTailRuns WithTailWP
  Statements StatementCheck StatementRuns StatementRecoveryWP StatementFinallyWP StatementRaise StatementRaiseWP
  StatementTyping WithLink.

From SnakeEyes.Palladium Require Import PhaseRuns StageJob ManagerJobs ManagerStackRuns
  StatementLink CatchDecision CatchWP CatchSlotWP ScopeLoan
  NestedCatch NestedCatchRuns NestedCatchWP.

(* A frame can select a different handler stack at every recursive
   call. Both manager calls and typed tests borrow that same stack. *)
Section Stack.
  Context {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable inject : frame_code Id -> A.
  Variable table : pools Id.
  Definition suite_stack missing policy :=
    suite_job (λ t, manager_calls p t config (none_value config))
      (λ t xs, inline_job (p t) inject table (body_inputs xs)) missing policy s.
End Stack.

Section StackRuns.
  Context `{EqDecision Name} {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id F A B.
  Variable seg : segment api python.
  Variable native : handler_stack Id -> participant W Id Id (option N) C K.
  Variable table : pools Id.
  Local Notation actual := (λ t, replace_calls api (call (stack_semantics (p t)))).
  Local Notation model := (λ t, stack_context p t config).

  Theorem stack_suite_exact_at
      (select : handler_stack Id -> Id -> list Id -> W -> destination F N)
      missing policy names (source : Suite.source Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    lower_suite table names (length xs) source = Some code ->
    job_effect (suite_stack p s config (embed_code seg) table missing policy code xs) w None
      (suite_effect actual model table missing policy s names source xs w) local_pending.
  Proof.
    intros Hr Hp Hcheck.
    apply (suite_exact actual model table _ _ _
      (λ t, stack_manager_effects p t config (none_value config))); try done.
    intros t ns result ops ys u Hys Hcode.
    destruct (object_code_valid _ _ _ _ ys Hys Hcode) as [Hargs [Hlower _]].
    rewrite (Hp t). by apply (inline_effect (select t) api python seg (native t) _ _ _ Hr).
  Qed.

End StackRuns.

Section Execution.
  Context `{EqDecision Name} {W Slot Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : handler_stack Id -> participant W Id Id (option Native) C K.
  Variable table : pools Id.
  Variable identity : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation actual := (λ t, replace_calls api (call (stack_semantics (p t)))).
  Local Notation model := (λ t, stack_context p t config).
  Local Notation hold := (root γ).
  Local Notation refs := (list_roots γ).
  Local Notation fixed := (refs (fixed_slots identity table)).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Local Notation managed := (state s).
  Local Notation core := (graph_runtime heap γ id (λ w _,extra w)).
  Local Notation linked_at t := (call_spec (stack_semantics (p t)) (physical δ core) hold
    (stack_call (p t) δ)).
  Local Notation needs := (λ t, statement_services (actual t) table γ heap extra).
  Local Notation execute := (λ t xs, inline_job (p t) (embed_code seg) table (body_inputs xs)).
  Local Notation protocol := (λ t, manager_calls p t config (none_value config)).
  Local Notation ops t proj := (job_binding δ (proj (protocol t))).
  Variable names : list Name.
  Variable source : Suite.source Name.
  Variable code : Suite.code.
  Variable xs : list Id.
  Variable w : W.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Local Notation ready := (suite_needs actual model table needs missing policy s names source code xs w).
  Local Notation action := (suite_effect actual model table missing policy s names source).
  Local Notation proof := (job_wp δ
    (suite_stack p s config (embed_code seg) table missing policy code xs)
    (statement_post managed hold fixed action xs w)).
  Local Notation invalid :=
    (□ ∀ t e x, inactive_control γ heap extra
      (invalid_target (policy (push_frame (Some e) t)) e x))%I.

  Section Calls.
  Variable loan : handler_stack Id -> W -> iProp Σ.
  Variable kept : handler_stack Id -> iProp Σ.
  Hypothesis Hsplit : scope_split γ η extra loan kept.
  Local Notation service t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation scoped t := (call_spec (stack_semantics (p t)) (physical δ (service t))
    hold (stack_call (p t) δ)).
  Variable select : handler_stack Id -> Id -> list Id -> W -> destination Frame Native.
  Local Notation services_at := (λ t, statement_services (actual t) table γ heap (loan t)).
  Local Notation selected_ready :=
    (suite_needs actual model table services_at missing policy s names source code xs w).

  Theorem link_suite_at :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    lower_suite table names (length xs) source = Some code -> selected_ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    inactive_control γ heap extra missing -∗ invalid -∗ (□ ∀ t, scoped t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hready Hargs.
    iIntros "#Hinactive #Hinvalid #Hcalls #Hlookup #Htest".
    iApply (typed_suite actual model table services_at state hold fixed δ protocol execute missing policy
      s names source code xs w Hcheck Hready with "[]").
    unfold suite_rules. repeat iSplitL "".
    - iApply (statement_rules_at p config api python seg native table identity γ η δ
        heap extra loan kept Hsplit select Hr Hp Hargs with "Hcalls Hlookup Htest").
    - iApply managed_recovery.
    - iApply managed_finally.
    - iApply (managed_raise with "Hinactive").
    - iIntros "!>" (t e). by iApply managed_access.
    - iIntros "!>" (t e). iApply managed_decision. iIntros "!>" (x). iApply "Hinvalid".
  Qed.

  End Calls.

  Theorem link_suite :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    lower_suite table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    inactive_control γ heap extra missing -∗ invalid -∗ (□ ∀ t, linked_at t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof. exact (link_suite_at _ _ (retain_scope γ η extra) (λ _,choose)). Qed.

  Theorem link_direct_suite :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    lower_suite table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    graph (special_methods config) = heap -> no_binding_needed config ->
    (∀ which x u, live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    inactive_control γ heap extra missing -∗ invalid -∗ (□ ∀ t, linked_at t) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs Hgraph Hd Hmissing Htest.
    iIntros "#Hinactive #Hinvalid #Hcalls".
    iApply (link_suite Hr Hp Hcheck Hneeded Hargs with "Hinactive Hinvalid Hcalls [] []").
    - iIntros "!>" (t). by iApply (stack_lookup_direct _ _ _ _ _ _ _ _ _ Hgraph Hd Hmissing).
    - iIntros "!>" (t). by iApply (stack_test_direct _ _ _ _ _ _ _ _ _ Htest).
  Qed.
End Execution.
