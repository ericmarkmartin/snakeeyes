From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import Ownership RootList Size ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Lockstep HandlerAssets ScopedCompletion
  Phases PhaseRuns PhaseWP GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping ManagerStack ManagerStackRuns ManagerSafety ManagerOutcome ManagerWitness
  StatementSlots Statements StatementCheck StatementLink StatementGraph StatementConclusion
  StatementRuns WithTailRuns ShadowProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerBounds StatementBindings StatementContract.

Local Open Scope nat_scope.

Definition statement_trace identity answer log σ out (z : manager_memory * option nat) :=
  statement_observation outer_scope manager_heap [] (fixed_slots identity shadow_table)
    answer Replaced out (erase z.1,z.2) ∧ z.1.1.2 = log ∧ preserved σ z.1.2.

Section Statement.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable fails : bool.
  Variable identity : nat.
  Variable names : list string.
  Variable source : Stmt.statement string.
  Variable code : Stmt.code.
  Variable xs : list nat.
  Variable w : access_state.
  Variable log : list nat.
  Variable n : nat.
  Variable out : local_result nat nat nat.
  Variable final : list nat.
  Local Notation job := (local_program ptr syms fails code xs).
  Local Notation action := (local_semantics ptr syms fails names source).
  Local Notation fixed := (fixed_slots identity shadow_table).
  Local Notation channel := (λ r : local_result nat nat nat, fixed ++ r.1).
  Local Notation initial σ := (((w,log),σ),None).
  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state manager_memory nat); handlersΣ nat].

  Hypothesis checked : check_parameters shadow_table names (length xs) source = Some code.
  Hypothesis Htrace : history syms (action xs) (w,log) n out (Replaced,final).

  (* A concrete witness needs enough room for native call frames.
     The independent all-runs theorem below does not assume room. *)
  Lemma compiled_local_run σ :
    linked syms σ -> capacity σ n ->
    ∃ τ, job_finishes job (initial σ) out (((Replaced,final),τ),local_pending out)
      ∧ preserved σ τ.
  Proof.
    intros Hlink Hroom.
    destruct (proj2 (Htrace σ Hlink) Hroom) as (τ & Hrun & Hp).
    exists τ. split; last done.
    apply (local_program_runs ptr syms fails names source code xs _ checked).
    by exists ((Replaced,final),τ).
  Qed.

  Theorem compiled_local_safe σ :
    statement_sites code = [] ->
    Forall (live (manager_heap w)) ((fixed ++ xs) ++ handled_ids outer_scope) ->
    linked syms σ ->
    adequate (Λ:=sequential_language (job_machine job)) NotStuck
      (job_start job) (initial σ) (statement_trace identity out final σ).
  Proof.
    intros Hsites Hlive Hlink.
    have H : adequate (Λ:=sequential_language (job_machine job)) NotStuck
        (job_start job) (initial σ)
        (scoped_exit outer_scope manager_public [] local_observation channel (action xs ((w,log),σ))).
    { apply (statement_graph_safe outer_scope manager_public [] fixed xs action job
        ((w,log),σ) resources (λ γ v, method_resources syms (manager_extra γ) v None) []).
      - apply manager_closed.
      - done.
      - by iIntros (γ) "H _ _"; iFrame.
      - intros Hinv γ η δ.
        have Hneeded := proj2 (proj2 (proj1 (parameters_valid _ _ _ _ _) checked)).
        pose proof (no_statement_services (Σ:=resources) (shadow_effective fails)
          (shadow_models fails) shadow_table γ manager_heap (λ u, manager_extra γ u None)
          outer_scope names source code xs w Hneeded Hsites) as Hready.
        pose proof (local_program_link (Σ:=resources) ptr syms fails identity names source
          code xs checked γ η δ ((w,log),σ) Hlink Hready) as Hspec.
        iIntros "Hf Hxs Hw". iApply (Hspec with "Hf Hxs Hw"). }
    destruct H as [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] err] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (Herr & Hact & Hclosed & Hlive').
    destruct (proj1 (Htrace σ Hlink) _ _ _ Hact) as [-> [-> Hp]].
    cbn [fst snd] in Herr. subst err. destruct out as [ys [a|e]]; done.
  Qed.
End Statement.

Definition linked_locals fails identity code xs w out log :=
  let j := local_program handles symbols_here fails code xs in
  let start := (((w,[]),initial_c),None) in
  (∃ τ, job_finishes j start out (((Replaced,log),τ),local_pending out)
       ∧ preserved initial_c τ) ∧
  adequate (Λ:=sequential_language (job_machine j)) NotStuck (job_start j) start
    (statement_trace identity out log initial_c).

Theorem checked_locals fails identity names source code xs w n out log :
  check_parameters shadow_table names (length xs) source = Some code ->
  statement_sites code = [] ->
  Forall (live (manager_heap w)) ((fixed_slots identity shadow_table ++ xs) ++ handled_ids outer_scope) ->
  history symbols_here (local_semantics handles symbols_here fails names source xs)
    (w,[]) n out (Replaced,log) ->
  n ≤ 1 ->
  linked_locals fails identity code xs w out log.
Proof.
  intros Hcheck Hsites Hlive Htrace Hsize. split.
  - apply (compiled_local_run handles symbols_here fails names source code xs w [] n out log
      Hcheck Htrace initial_c methods_linked).
    exact (capacity_down _ _ _ Hsize (empty_capacity 1 ltac:(by vm_compute))).
  - exact (compiled_local_safe handles symbols_here fails identity names source code xs w [] n out
      log Hcheck Htrace initial_c Hsites Hlive methods_linked).
Qed.
