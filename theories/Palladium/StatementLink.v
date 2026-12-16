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
  Statements StatementCheck StatementRuns StatementTyping WithLink.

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
  Variable native : participant W Id Id (option Native) C K.
  Variable table : pools Id.
  Variable identity : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation actual := (replace_calls api (call (stack_semantics (p s)))).
  Local Notation model := (stack_context p s config).
  Local Notation hold := (root γ).
  Local Notation refs := (list_roots γ).
  Local Notation fixed := (refs (fixed_slots identity table)).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Local Notation managed := (state s).
  Local Notation core := (graph_runtime heap γ id (λ w _,extra w)).
  Local Notation linked_at t := (call_spec (stack_semantics (p t)) (physical δ core) hold
    (stack_call (p t) δ)).
  Local Notation needs := (statement_services actual table γ heap extra).
  Local Notation execute := (λ xs, inline_job (p s) (embed_code seg) table (body_inputs xs)).
  Local Notation program := (statement_stack p s config (embed_code seg) table).

  Lemma statement_loans xs :
    fixed ∗ refs xs ⊣⊢ hold identity ∗ refs (input_roots table (body_inputs xs)).
  Proof.
    have Hxs : stack_roots (body_inputs xs) = xs.
    { induction xs as [|x xs IH]; first done. by rewrite /body_inputs fmap_cons /= IH. }
    by rewrite /fixed_slots /input_roots Hxs list_roots_cons list_roots_app assoc.
  Qed.

  Lemma stack_expression_rules :
    returns_from seg -> p s = mixed choose python native ->
    linked_at s -∗ expression_rules (Name:=Name) actual table needs managed hold fixed δ execute.
  Proof.
    intros Hr Hp. iIntros "#Hlink !>" (ns stmt ops xs w Hlen Hcode Hneeds) "Hl [Hw Hs]".
    destruct (object_code_valid _ _ _ _ _ Hlen Hcode) as [Hinputs [Hlower Hsort]].
    iDestruct (statement_loans with "Hl") as "[Hcode Hin]".
    iEval (rewrite Hp) in "Hlink". rewrite Hp in Hneeds |- *.
    iPoseProof (wp_checked_inline api python seg native _ γ δ heap (λ u _,extra u)
      table _ _ Hr _ _ _ Hinputs Hlower Hsort Hneeds with "Hlink Hin Hw") as "H".
    iApply (sequential_wand with "H"). iIntros (r) "H".
    iDestruct "H" as (u Hrun) "(Hin & Hr & Hw)". iExists u.
    iSplit; first done. iSplitL "Hcode Hin"; last by iFrame.
    iApply statement_loans. by iFrame.
  Qed.

  Local Notation protocol := (manager_calls p s config (none_value config)).
  Local Notation ops proj := (job_binding δ (proj protocol)).
  Variable names : list Name.
  Variable source : Stmt.statement Name.
  Variable code : Stmt.code.
  Variable xs : list Id.
  Variable w : W.
  Local Notation ready := (statement_needs actual model table needs names source code xs w).
  Local Notation action := (evaluate_statement actual model table names source).
  Local Notation proof := (job_wp δ (program code xs)
    (statement_post managed hold fixed action xs w)).

  Theorem link_statement :
    returns_from seg -> p s = mixed choose python native ->
    check_parameters table names (length xs) source = Some code -> ready ->
    exit_inputs_ready heap model (none_value config) ->
    (□ ∀ t, linked_at t) -∗
    method_spec model managed hold (ops lookup_job) -∗
    scoped_test_spec model state hold s (ops verdict_job) -∗
    fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hready Hargs.
    apply parameters_valid in Hcheck as (_ & Hlen & Hemit).
    iIntros "#Hcalls #Hlookup #Htest".
    iPoseProof ("Hcalls" $! s) as "#Hbase".
    iPoseProof (stack_discard p s config (none_value config) γ η δ heap extra) as "#Hdrop".
    iPoseProof (stack_restore p s config (none_value config) γ η δ heap extra) as "#Hrestore".
    iPoseProof (stack_enter p s config (none_value config) γ η δ heap extra
      with "Hbase") as "#Henter".
    iPoseProof (stack_exit p s config (none_value config) γ η δ heap extra Hargs
      with "Hcalls") as "#Hexit".
    iApply (typed_statement actual model table needs managed hold fixed δ protocol execute
      names source code xs w Hlen Hemit Hready with "[] [] [] []").
    - by iApply (stack_expression_rules Hr Hp).
    - iApply (implement_enter with "[] Henter Hdrop").
      iApply (implement_capture with "Hlookup Hdrop").
    - iApply (implement_scoped_leave with "Hexit Htest Hrestore Hdrop").
    - iApply close_with_slots.
  Qed.

  Theorem link_direct_statement :
    returns_from seg -> p s = mixed choose python native ->
    check_parameters table names (length xs) source = Some code -> ready ->
    exit_inputs_ready heap model (none_value config) ->
    graph (special_methods config) = heap -> no_binding_needed config ->
    (∀ which x u, live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    (□ ∀ t, linked_at t) -∗ fixed -∗ refs xs -∗ managed w None -∗ proof.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs Hgraph Hd Hmissing Htest.
    iIntros "#Hcalls".
    iApply (link_statement Hr Hp Hcheck Hneeded Hargs with "Hcalls [] []").
    - by iApply (stack_lookup_direct _ _ _ _ _ _ _ _ _ Hgraph Hd Hmissing).
    - by iApply (stack_test_direct _ _ _ _ _ _ _ _ _ Htest).
  Qed.
End Execution.
