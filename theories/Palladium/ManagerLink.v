From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.
From SnakeEyes.Palladium Require Import ManagerAssets ManagerWP
  ManagerCalls ManagerExit ManagerCleanup ManagerSimple ManagerSimpleWP.

Section Jobs.
  Context {W Slot Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation body := (stack_block p s block).
  Local Notation hold := (root γ).
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation ticket := (frame_ticket η).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation shared := (physical δ core).
  Local Notation linked t := (call_spec (stack_semantics (p t)) shared hold (stack_call (p t) δ)).

  Local Notation entry := (job_binding δ (manager_program jobs)).
  Local Notation run_job projection := (job_binding δ (projection jobs)).

  (* Clients can replace the atomic lookup and truth conversion
     proofs independently, including descriptors and effects. *)
  Theorem link_manager :
    (∀ w, live (heap w) block) ->
    exit_inputs_ready heap model (none_value config) ->
    (□ ∀ t, linked t) -∗
    method_spec model (managed s) hold (run_job lookup_job) -∗
    scoped_test_spec model managed hold s (run_job verdict_job) -∗
    context_spec model (managed s) hold body hold entry.
  Proof.
    iIntros (Hblock Hargs) "#Hcalls #Hlookup #Htest".
    iPoseProof ("Hcalls" $! s) as "#Hbase".
    iPoseProof (stack_discard p s config block γ η δ heap extra) as "#Hdrop".
    iPoseProof (stack_restore p s config block γ η δ heap extra) as "#Hrestore".
    iPoseProof (stack_enter p s config block γ η δ heap extra with "Hbase") as "#Henter".
    iPoseProof (stack_block_proof p s config block γ η δ heap extra Hblock
      with "Hbase") as "#Hblock".
    iPoseProof (stack_exit p s config block γ η δ heap extra Hargs
      with "Hcalls") as "#Hexit".
    iPoseProof (implement_scoped_manager model managed ticket hold s
      (run_job release_job) (run_job exit_job) (run_job verdict_job) (run_job restore_job)
      hold (run_job lookup_job) (run_job enter_job) body (run_job block_job)
      with "Hlookup Hdrop Henter Hblock Hexit Htest Hrestore") as "#H".
    iIntros "!>" (x w) "Hx Hw". iApply wp_manager. by iApply ("H" with "Hx Hw").
  Qed.

  Theorem link_direct_manager :
    (∀ w, live (heap w) block) ->
    exit_inputs_ready heap model (none_value config) ->
    graph (special_methods config) = heap ->
    no_binding_needed config ->
    (∀ which x w, live (heap w) (missing_error config which x w)) ->
    verdict_ready config heap ->
    (□ ∀ t, linked t) -∗ context_spec model (managed s) hold body hold entry.
  Proof.
    iIntros (Hlive Hargs Hgraph Hd Hmissing Htest) "#H".
    iApply (link_manager Hlive Hargs with "H").
    - by iApply (stack_lookup_direct _ _ _ _ _ _ _ _ _ Hgraph Hd Hmissing).
    - by iApply (stack_test_direct _ _ _ _ _ _ _ _ _ Htest).
  Qed.
End Jobs.
