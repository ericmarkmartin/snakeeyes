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
Section Execution.
  Context `{EqDecision Name} {W Slot Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id ->
    procedures W Id Id Frame Native (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Variable code : with_code.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation body := (suite source).
  Local Notation table := (body_pool body).
  Local Notation actual := (replace_calls api (call (stack_semantics (p s)))).
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (with_jobs p (embed_code seg) s config table xs code).
  Local Notation hold := (root γ).
  Local Notation locals := (list_roots γ (lexical_roots source xs)).
  Local Notation managed := (managed_runtime γ η δ heap extra s).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation linked := (call_spec (stack_semantics (p s))
    (physical δ core) hold (stack_call (p s) δ)).
  Local Notation needed := (with_services actual model source xs code γ heap extra).
  Local Notation acquire := (acquire_expression actual source xs).

  Local Notation protocol := (manager_calls p s config (none_value config)).
  Local Notation ops proj := (job_binding δ (proj protocol)).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Local Notation linked_at t := (call_spec (stack_semantics (p t)) (physical δ core) hold
    (stack_call (p t) δ)).
  Local Notation action := (evaluate_with actual source xs model).
  Local Notation program := (with_program p (embed_code seg) s config table xs code).
  Local Notation proof w := (job_wp δ program (with_post managed hold locals action w)).

  Lemma close_with_slots : ⊢ close_locals hold managed.
  Proof.
    iIntros "!>" (slots w err) "Hr [(Ht & Hg & Hextra) Hs]".
    iMod (return_arguments γ _ _ slots with "Hg Hr") as "Hg".
    by iModIntro; iFrame.
  Qed.

  Theorem link_with w :
    returns_from seg -> p s = mixed choose python native ->
    object_with source (length xs) = Some code ->
    needed w -> exit_inputs_ready heap model (none_value config) ->
    (□ ∀ t, linked_at t) -∗
    method_spec model managed hold (ops lookup_job) -∗
    scoped_test_spec model state hold s (ops verdict_job) -∗
    locals -∗ managed w None -∗ proof w.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs.
    iIntros "#Hcalls #Hlookup #Htest Hl Hw".
    iPoseProof ("Hcalls" $! s) as "#Hbase".
    iPoseProof (stack_discard p s config (none_value config) γ η δ heap extra) as "#Hdrop".
    iPoseProof (stack_restore p s config (none_value config) γ η δ heap extra) as "#Hrestore".
    iPoseProof (stack_enter p s config (none_value config) γ η δ heap extra
      with "Hbase") as "#Henter".
    iPoseProof (stack_exit p s config (none_value config) γ η δ heap extra Hargs
      with "Hcalls") as "#Hexit".
    iApply (wp_with_program model managed hold locals acquire
      (suite_expression actual source xs) jobs δ (with_header p (embed_code seg) s table xs code) w
      with "[] [] [] [] [Hl Hw]").
    - iApply (implement_enter with "[] Henter Hdrop").
      iApply (implement_capture with "Hlookup Hdrop").
    - iApply (typed_suite p s config choose api python seg native source xs code γ η δ
        heap extra Hr Hp Hcheck w Hneeded with "Hbase").
    - iApply (implement_scoped_leave with "Hexit Htest Hrestore Hdrop").
    - iApply close_with_slots.
    - iApply (typed_header p s config choose api python seg native source xs code γ η δ
        heap extra Hr Hp Hcheck w Hneeded with "Hbase Hl Hw").
  Qed.

  (* The simple installation already covers method changes during
     evaluation, entry or exit. More general lookup and truth
     operations can be supplied independently to [link_with]. *)
  Theorem link_with_direct w :
    returns_from seg -> p s = mixed choose python native ->
    object_with source (length xs) = Some code ->
    needed w -> exit_inputs_ready heap model (none_value config) ->
    graph (special_methods config) = heap ->
    no_binding_needed config ->
    (∀ which x u, live (heap u) (missing_error config which x u)) ->
    verdict_ready config heap ->
    (□ ∀ t, linked_at t) -∗ locals -∗ managed w None -∗ proof w.
  Proof.
    intros Hr Hp Hcheck Hneeded Hargs Hgraph Hd Hmissing Htest.
    iIntros "#Hcalls Hl Hw".
    iApply (link_with w Hr Hp Hcheck Hneeded Hargs with "Hcalls [] [] Hl Hw").
    - by iApply (stack_lookup_direct _ _ _ _ _ _ _ _ _ Hgraph Hd Hmissing).
    - by iApply (stack_test_direct _ _ _ _ _ _ _ _ _ Htest).
  Qed.
End Execution.
