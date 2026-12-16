From iris.program_logic Require Import weakestpre adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Language Lockstep Phases PhaseRuns ManagerJobs
  HandlerAssets ScopedCompletion StatementSlots WithTailRuns StatementTrace StatementGraph.

Section Exact.
  Context {W : Type} `{Countable Id}.
  Variable s : handler_stack Id.
  Variable heap : W -> object_heap Id.
  Variable caller fixed : list Id.
  Local Notation output := (local_result Id Id Id).
  Variable action : W -> output -> W -> Prop.
  Variable j : sequential_job (W * option Id) output.
  Variable w : W.
  Variable answer : output.
  Variable after : W.
  Local Notation machine := (sequential_language (job_machine j)).
  Local Notation retained := (λ out : output, fixed ++ out.1).

  Definition statement_observation out σ :=
    out = answer ∧ σ = (after,local_pending out) ∧ heap_closed (heap after) ∧
    Forall (live (heap after))
      (completion_output (local_observation out) ++ retained out ++ caller ++ handled_ids s).

  Lemma statement_conclusion :
    transition_at action w answer after ->
    job_effect j w None (action w) local_pending ->
    ∀ out σ, job_finishes j (w,None) out σ <->
      out = answer ∧ σ = (after,local_pending out).
  Proof.
    intros Hact Hrun out σ. rewrite Hrun. split.
    - intros (u & Hr & ->). by apply Hact in Hr as [-> ->].
    - intros [-> ->]. exists after. split; last done. by apply Hact.
  Qed.

  Theorem statement_safe_result :
    transition_at action w answer after ->
    adequate (Λ:=machine) NotStuck (job_start j) (w,None)
      (scoped_exit s heap caller local_observation retained (action w)) ->
    adequate (Λ:=machine) NotStuck (job_start j) (w,None) statement_observation.
  Proof.
    intros Hact [Hdone Hsteps]. constructor; last done.
    intros rest [u err] out Hrun.
    destruct (Hdone rest _ _ Hrun) as (Herr & Hstep & Hclosed & Hlive).
    apply Hact in Hstep as [-> Hu]. cbn [fst snd] in Herr,Hu.
    subst u err. unfold statement_observation. destruct answer as [ys [v|e]]; done.
  Qed.
End Exact.
