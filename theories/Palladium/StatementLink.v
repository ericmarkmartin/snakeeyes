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
  StatementTyping WithLink ScopeLoan ManagerTest.

Definition fixed_slots {Id} (identity : Id) (table : pools Id) := identity :: pool_roots table.
Definition statement_services {W} `{Countable Id, !objectsG Σ Id}
    (api : expression_runtime W Id) (table : pools Id) γ heap (extra : W -> iProp Σ) xs :=
  services api table (body_inputs xs) γ heap (private_roots (λ w _,extra w)) SharedCalls [].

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
  Local Notation program := (statement_stack p s config (embed_code seg) table).

  Lemma statement_loans xs :
    fixed ∗ refs xs ⊣⊢ hold identity ∗ refs (input_roots table (body_inputs xs)).
  Proof.
    have Hxs : stack_roots (body_inputs xs) = xs.
    { induction xs as [|x xs IH]; first done. by rewrite /body_inputs fmap_cons /= IH. }
    by rewrite /fixed_slots /input_roots Hxs list_roots_cons list_roots_app assoc.
  Qed.

  Local Notation protocol := (λ t, manager_calls p t config (none_value config)).
  Local Notation ops t proj := (job_binding δ (proj (protocol t))).
  Variable names : list Name.
  Variable source : Stmt.statement Name.
  Variable code : Stmt.code.
  Variable xs : list Id.
  Variable w : W.
  Section Calls.
  Variable loan : handler_stack Id -> W -> iProp Σ.
  Variable kept : handler_stack Id -> iProp Σ.
  Hypothesis Hsplit : scope_split γ η extra loan kept.
  Local Notation service t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation scoped t := (call_spec (stack_semantics (p t)) (physical δ (service t))
    hold (stack_call (p t) δ)).
  Variable select : handler_stack Id -> Id -> list Id -> W -> destination Frame Native.
  Local Notation services_at := (λ t, statement_services (actual t) table γ heap (loan t)).

  Lemma expression_rules_at t :
    returns_from seg -> p t = mixed (select t) python (native t) ->
    scoped t -∗ expression_rules (Name:=Name) (actual t) table (services_at t)
      (state t) hold fixed δ (execute t).
  Proof.
    intros Hr Hp. iIntros "#Hlink !>" (ns stmt ops ys v Hlen Hcode Hneeds) "Hl [(Ht & Hg & Hex) Hs]".
    destruct (object_code_valid _ _ _ _ _ Hlen Hcode) as [Hinputs [Hlower Hsort]].
    iDestruct (statement_loans with "Hl") as "[Hcode Hin]".
    iCombine "Hex Hs" as "Hboth". iEval (rewrite (Hsplit t v)) in "Hboth".
    iDestruct "Hboth" as "[Hl Hkpt]".
    iEval (rewrite Hp) in "Hlink". rewrite Hp in Hneeds |- *.
    iPoseProof (wp_checked_inline api python seg (native t) _ γ δ heap (λ u _,loan t u)
      table _ _ Hr _ _ _ Hinputs Hlower Hsort Hneeds with "Hlink Hin [$Ht $Hg $Hl]") as "H".
    iApply (sequential_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (u Hrun) "(Hin & Hr & Ht & Hg & Hl)".
    iCombine "Hl Hkpt" as "Hboth". iEval (rewrite -(Hsplit t u)) in "Hboth".
    iDestruct "Hboth" as "[Hex Hs]". iExists u.
    iSplit; first done. iSplitL "Hcode Hin"; last by iFrame.
    iApply statement_loans. by iFrame.
  Qed.

  Section Tests.
  Variable profile : handler_stack Id -> manager_services W Id Slot.
  Variable test : handler_stack Id -> Id * Id ->
    sequential_job (W * option Id) (api_result bool Id).
  Local Notation profiled := (λ t,stack_context p t (profile t)).
  Local Notation custom := (λ t,install_test
    (manager_calls p t (profile t) (none_value (profile t))) (test t)).
  Local Notation use_job t op := (job_binding δ (op (custom t))).

  (* The supplied test can have an interpreter of its own. It
     borrows the handled exception through the scoped contract.
     Lookup, invocation and restoration keep the same stack rules. *)
  Theorem statement_rules_using :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    (∀ t, exit_inputs_ready heap (profiled t) (none_value (profile t))) ->
    (□ ∀ t, scoped t) -∗
    (□ ∀ t, method_spec (profiled t) (state t) hold (use_job t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (profiled t) state hold t (use_job t verdict_job)) -∗
    □ ∀ t, statement_rules (Name:=Name) (actual t) (profiled t) table (services_at t)
      (state t) hold fixed δ (custom t) (execute t).
  Proof.
    iIntros (Hr Hp Hargs) "#Hcalls #Hlookup #Htest".
    iIntros "!>" (t).
    iPoseProof ("Hcalls" $! t) as "#Hbase".
    iPoseProof ("Hlookup" $! t) as "#Hmethod".
    iPoseProof ("Htest" $! t) as "#Hverdict".
    iPoseProof (stack_discard p t (profile t) (none_value (profile t)) γ η δ heap extra) as "#Hdrop".
    iPoseProof (stack_restore p t (profile t) (none_value (profile t)) γ η δ heap extra) as "#Hrestore".
    iPoseProof (stack_enter_scoped p t (profile t) (none_value (profile t)) γ η δ heap extra loan kept Hsplit
      with "Hbase") as "#Henter".
    iPoseProof (stack_exit_scoped p t (profile t) (none_value (profile t)) γ η δ heap extra loan kept Hsplit (Hargs t)
      with "Hcalls") as "#Hexit".
    iSplit; first by iApply (expression_rules_at t Hr (Hp t)).
    iSplit.
    - iApply (implement_enter with "[] Henter Hdrop").
      iApply (implement_capture with "Hmethod Hdrop").
    - iSplit; last iApply close_with_slots.
      iApply (implement_scoped_leave with "Hexit Hverdict Hrestore Hdrop").
  Qed.

  Section Service.
  Variable missing : inactive_service W Id.
  Local Notation ready := (statement_needs_with actual profiled table services_at missing s names source code xs w).
  Local Notation action := (evaluate_statement_with actual profiled table missing s names source).
  Local Notation proof := (job_wp δ
    (statement_job_with custom execute missing s code xs)
    (statement_post managed hold fixed action xs w)).

  Theorem link_statement_using :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (profiled t) (none_value (profile t))) ->
    inactive_control γ heap extra missing -∗ (□ ∀ t, scoped t) -∗
    (□ ∀ t, method_spec (profiled t) (state t) hold (use_job t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (profiled t) state hold t (use_job t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hready Hargs.
    apply parameters_valid in Hcheck as (_ & Hlen & Hemit).
    iIntros "#Hinactive #Hcalls #Hlookup #Htest".
    iApply (typed_statement actual profiled table services_at state hold fixed δ custom execute
      missing s names source code xs w Hlen Hemit Hready with "[] [] [] []").
    4: iApply (managed_raise with "Hinactive").
    3: iApply managed_finally.
    2: iApply managed_recovery.
    iApply (statement_rules_using Hr Hp Hargs with "Hcalls Hlookup Htest").
  Qed.

  End Service.
  End Tests.

  (* Both ordinary suites and typed catch clauses use the same
     evaluations and manager operations at any handler depth. *)
  Theorem statement_rules_at :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    (□ ∀ t, scoped t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    □ ∀ t, statement_rules (Name:=Name) (actual t) (model t) table (services_at t)
      (state t) hold fixed δ (protocol t) (execute t).
  Proof.
    apply (statement_rules_using (λ _,config) (λ t,verdict_job (protocol t))).
  Qed.

  Section Service.
  Variable missing : inactive_service W Id.
  Local Notation ready := (statement_needs_with actual model table services_at missing s names source code xs w).
  Local Notation action := (evaluate_statement_with actual model table missing s names source).
  Local Notation proof := (job_wp δ
    (statement_stack_with p s config (embed_code seg) table missing code xs)
    (statement_post managed hold fixed action xs w)).

  Theorem link_statement_at :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    inactive_control γ heap extra missing -∗ (□ ∀ t, scoped t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    apply (link_statement_using (λ _,config) (λ t,verdict_job (protocol t))).
  Qed.

  End Service.
  End Calls.

  Lemma stack_expression_rules t :
    returns_from seg -> p t = mixed choose python (native t) ->
    linked_at t -∗ expression_rules (Name:=Name) (actual t) table (needs t)
      (state t) hold fixed δ (execute t).
  Proof. exact (expression_rules_at _ _ (retain_scope γ η extra) (λ _,choose) t). Qed.

  Theorem linked_statement_rules :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    (□ ∀ t, linked_at t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    □ ∀ t, statement_rules (Name:=Name) (actual t) (model t) table (needs t)
      (state t) hold fixed δ (protocol t) (execute t).
  Proof. exact (statement_rules_at _ _ (retain_scope γ η extra) (λ _,choose)). Qed.

  Section Service.
  Variable missing : inactive_service W Id.
  Local Notation ready := (statement_needs_with actual model table needs missing s names source code xs w).
  Local Notation action := (evaluate_statement_with actual model table missing s names source).
  Local Notation proof := (job_wp δ
    (statement_stack_with p s config (embed_code seg) table missing code xs)
    (statement_post managed hold fixed action xs w)).

  Theorem link_statement_with :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    inactive_control γ heap extra missing -∗ (□ ∀ t, linked_at t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof. exact (link_statement_at _ _ (retain_scope γ η extra) (λ _,choose) missing). Qed.

  Theorem link_direct_statement_with :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    graph (special_methods config) = heap -> no_binding_needed config ->
    (∀ which x u, live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    inactive_control γ heap extra missing -∗ (□ ∀ t, linked_at t) -∗ fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs Hgraph Hd Hmissing Htest.
    iIntros "#Hinactive #Hcalls".
    iApply (link_statement_with Hr Hp Hcheck Hneeded Hargs with "Hinactive Hcalls [] []").
    - iIntros "!>" (t). by iApply (stack_lookup_direct _ _ _ _ _ _ _ _ _ Hgraph Hd Hmissing).
    - iIntros "!>" (t). by iApply (stack_test_direct _ _ _ _ _ _ _ _ _ Htest).
  Qed.
  End Service.

  Local Notation ready := (statement_needs actual model table needs s names source code xs w).
  Local Notation action := (evaluate_statement actual model table s names source).
  Local Notation proof := (job_wp δ (program code xs)
    (statement_post managed hold fixed action xs w)).

  Theorem link_statement :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    (□ ∀ t, linked_at t) -∗
    (□ ∀ t, method_spec (model t) (state t) hold (ops t lookup_job)) -∗
    (□ ∀ t, scoped_test_spec (model t) state hold t (ops t verdict_job)) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs.
    iApply (link_statement_with inactive_unavailable Hr Hp Hcheck Hneeded Hargs
      with "[]"). iApply no_inactive_control.
  Qed.

  Theorem link_direct_statement :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code -> ready ->
    (∀ t, exit_inputs_ready heap (model t) (none_value config)) ->
    graph (special_methods config) = heap -> no_binding_needed config ->
    (∀ which x u, live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    (□ ∀ t, linked_at t) -∗ fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs Hgraph Hd Hmissing Htest.
    iApply (link_direct_statement_with inactive_unavailable Hr Hp Hcheck Hneeded Hargs
      Hgraph Hd Hmissing Htest with "[]"). iApply no_inactive_control.
  Qed.
End Execution.
