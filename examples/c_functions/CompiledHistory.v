From iris.program_logic Require Import weakestpre adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Lockstep ScopedCompletion Phases PhaseRuns
  ManagerJobs StatementSlots WithTailRuns StatementGraph StatementConclusion.
From SnakeEyes.CAPI Require Import NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection ManagerBounds.

(* A statement may have a single public outcome and a precise determined
   history without fixing the allocator's choice of a fresh address.
   Keep the history in the postcondition and quantify over final C states. *)
Section History.
  Context {W Aux : Type} `{Countable Id}.
  Local Notation V := ((W * Aux) * state)%type.
  Local Notation output := (local_result Id Id Id).
  Variable syms : symbols.
  Variable action : V -> output -> V -> Prop.
  Variable job : sequential_job (V * option Id) output.
  Variable w : W.
  Variable before : Aux.
  Variable n : nat.
  Variable answer : output.
  Variable after : W.
  Variable final : Aux.
  Hypothesis Htrace : history syms action (w,before) n answer (after,final).
  Variable σ : state.
  Hypothesis Hlink : linked syms σ.
  Local Notation start := ((w,before),σ).
  Local Notation machine := (sequential_language (job_machine job)).

  Lemma history_finishes :
    job_effect job start None (action start) local_pending ->
    capacity σ n ->
    ∃ τ, job_finishes job (start,None) answer (((after,final),τ),local_pending answer)
         ∧ preserved σ τ.
  Proof.
    intros Hrun Hroom. destruct (proj2 (Htrace σ Hlink) Hroom) as (τ & Hr & Hp).
    exists τ. split; last done. apply Hrun. by exists ((after,final),τ).
  Qed.

  Variable s : handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable caller fixed : list Id.
  Local Notation retained := (λ r : output, fixed ++ r.1).
  Definition observed_history out (z : V * option Id) :=
    statement_observation s heap caller fixed answer after out (erase z.1,z.2) ∧
    z.1.1.2 = final ∧ preserved σ z.1.2.

  (* Safety makes no stack-space assumption. Capacity above is sufficient
     for the separate existence claim about a completing run. *)
  Theorem history_safe :
    adequate (Λ:=machine) NotStuck (job_start job) (start,None)
      (scoped_exit s (λ v, heap (erase v)) caller local_observation retained (action start)) ->
    adequate (Λ:=machine) NotStuck (job_start job) (start,None) observed_history.
  Proof.
    intros [Hdone Hsteps]. constructor; last done.
    intros rest [[v τ] err] r Hrun.
    destruct (Hdone rest _ _ Hrun) as (Herr & Hact & Hclosed & Hlive).
    destruct (proj1 (Htrace σ Hlink) _ _ _ Hact) as [-> [-> Hp]].
    cbn [fst snd] in Herr. subst err. unfold observed_history. destruct answer as [ys [a|e]]; done.
  Qed.
End History.
