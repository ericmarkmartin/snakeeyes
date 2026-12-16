From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager ExceptionStack Tracing.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing GraphBootstrap
  ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionGraph Lockstep
  SequentialWP HandlerAssets Phases PhaseWP ManagerAssets ScopedCompletion SortServices
  StatementSlots StatementRaise Statements StatementCheck StatementRuns StatementTyping StatementLink WithTailWP.

(* This syntactic test discharges operation requirements for programs
   using only local and literal loads, scalar constants and shared
   stack calls. A method proof is still needed for the calls. *)
Inductive statement_request :=
  | ExpressionRequest (op : instruction)
  | InactiveRaise.

Definition statement_ops ops := ExpressionRequest <$> service_sites SharedCalls ops.

(* A handler always has an active error. A cleanup can also run
   after a normal return, so it only inherits a known handler. *)
Fixpoint sites_under (active : bool) (c : Stmt.code) :=
  match c with
  | Stmt.Finish ops => statement_ops ops
  | Stmt.Manage ops _ body next =>
      statement_ops ops ++ sites_under active body ++ sites_under active next
  | Stmt.Handle body recover => sites_under active body ++ sites_under true recover
  | Stmt.Ensure _ body cleanup => sites_under active body ++ sites_under active cleanup
  | Stmt.Propagate => if active then [] else [InactiveRaise]
  end.
Definition statement_sites := sites_under false.

Lemma no_statement_ops ops : statement_ops ops = [] -> service_sites SharedCalls ops = [].
Proof. rewrite /statement_ops. by destruct (service_sites SharedCalls ops). Qed.

Lemma services_scoped `{EqDecision Name} {W Slot}
    `{Countable Id, !objectsG Σ Id} (api : handler_stack Id -> expression_runtime W Id)
    (model : handler_stack Id -> context_model W Id Slot Id) table γ heap (extra : handler_stack Id -> W -> iProp Σ)
    (missing : inactive_service W Id) t names (s : Stmt.statement Name) code xs w active :
  (active = true -> ∀ u, raise_ready missing t u) ->
  check_statement table names s = Some code -> sites_under active code = [] ->
  statement_needs_with api model table (λ scope, statement_services (api scope) table γ heap (extra scope))
    missing t names s code xs w.
Proof.
  revert t names code xs w active. induction s as
    [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
     suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros t names code xs w active Hv.
  - intros Hcheck Hsites. apply fmap_Some in Hcheck as (ops & _ & ->).
    by apply no_services, no_statement_ops.
  - intros Hcheck Hsites. apply check_manager_statement in Hcheck
      as (header & body & follow & -> & Hh & Hb & Hn).
    apply app_eq_nil in Hsites as [Hheader [Hbody Hnext]%app_eq_nil].
    split; first by apply no_services, no_statement_ops.
    intros saved v u _. split; first by apply (IHbody _ _ _ _ _ active).
    intros. by apply (IHnext _ _ _ _ _ active).
  - intros Hcheck Hsites. apply check_attempt in Hcheck as (body & recover & -> & Hb & Hr).
    apply app_eq_nil in Hsites as [Hbody Hrecover].
    split; first by apply (IHbody _ _ _ _ _ active). intros ys e u _.
    apply (IHhandler _ _ _ _ _ true); try done. intros _ z. by apply (raise_active _ _ _ e).
  - intros Hcheck Hsites. apply check_finally in Hcheck as (body & cleanup & -> & Hb & Hc).
    apply app_eq_nil in Hsites as [Hbody Hcleanup].
    apply needs_finally_with. split; first by apply (IHbody _ _ _ _ _ active).
    intros ys prior mid Hwork. apply (IHcleanup _ _ _ _ _ active); try done.
    intros Hactive z. destruct prior as [x|e]; [by apply Hv|by apply (raise_active _ _ _ e)].
  - intros [= <-] Hsites. apply Hv. by destruct active.
Qed.

Lemma services_under `{EqDecision Name} {W Slot}
    `{Countable Id, !objectsG Σ Id} (api : handler_stack Id -> expression_runtime W Id)
    (model : handler_stack Id -> context_model W Id Slot Id) table γ heap (extra : W -> iProp Σ)
    (missing : inactive_service W Id) t names (s : Stmt.statement Name) code xs w active :
  (active = true -> ∀ u, raise_ready missing t u) ->
  check_statement table names s = Some code -> sites_under active code = [] ->
  statement_needs_with api model table (λ scope, statement_services (api scope) table γ heap extra)
    missing t names s code xs w.
Proof. apply (services_scoped api model table γ heap (λ _,extra)). Qed.

Lemma no_statement_services `{EqDecision Name} {W Slot}
    `{Countable Id, !objectsG Σ Id} (api : handler_stack Id -> expression_runtime W Id)
    (model : handler_stack Id -> context_model W Id Slot Id) table γ heap (extra : W -> iProp Σ)
    t names (s : Stmt.statement Name) code xs w :
  check_statement table names s = Some code -> statement_sites code = [] ->
  statement_needs api model table (λ scope, statement_services (api scope) table γ heap extra)
    t names s code xs w.
Proof. intros. by apply (services_under _ _ _ _ _ _ inactive_unavailable _ _ _ _ _ _ false). Qed.

Definition local_observation {Id} (r : local_result Id Id Id) :=
  match r.2 with Returned x => Returned (Completed x) | Raised e => Raised e end.

Section Adequacy.
  Context {W : Type} `{Countable Id}.
  Variable s : handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable caller fixed xs : list Id.
  Variable action : local_effect W Id Id Id.
  Variable job : sequential_job (W * option Id) (local_result Id Id Id).
  Variable w : W.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id),
    !ghost_mapG Σ nat (handler_stack Id)}.
  Variable extra : object_names -> W -> iProp Σ.
  Local Notation rt γ η δ := (managed_runtime γ η δ heap (extra γ) s).

  (* The output locals may differ from the inputs. Their final
     liveness is checked along with the output or pending exception,
     fixed code and pool, caller references and enclosing scopes. *)
  Theorem statement_graph_safe reserve :
    heap_closed (heap w) ->
    Forall (live (heap w)) (reserve ++ (fixed ++ xs) ++ caller ++ handled_ids s) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w) ->
    (∀ `{!invGS Σ} γ η δ, list_roots γ fixed -∗ list_roots γ xs -∗ rt γ η δ w None -∗
      job_wp δ job (statement_post (rt γ η δ) (root γ) (list_roots γ fixed) action xs w)) ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (w,None)
      (scoped_exit s heap caller local_observation (λ r, fixed ++ r.1) (action xs w)).
  Proof.
    intros Hclosed Hlive Hinit Hrule.
    apply (scoped_completion_safe s heap caller _ _ _ job w (fixed ++ xs) Σ extra reserve);
      try done.
    intros Hinv γ η δ. rewrite list_roots_app.
    iIntros "[Hf Hxs] Hw". iPoseProof (Hrule _ γ η δ with "Hf Hxs Hw") as "H".
    iApply (sequential_wand with "H"). iIntros ([ys r]) "H".
    iDestruct "H" as (u Hrun) "(Hf & Hys & Hr & Hw)".
    iExists u. rewrite list_roots_app. iSplit; first done. by destruct r; iFrame.
  Qed.
End Adequacy.
