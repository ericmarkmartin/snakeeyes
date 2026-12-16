From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  Block Flow FlowCompiler Phases PhaseRuns ManagerJobs WithTailRuns StatementSlots StatementRaise
  CatchDecision NestedCatch NestedCatchRuns StoredLocals StoredBlock StoredRelease.

(* A block returns one value. Its implementation also returns the
   updated slots to the caller on either exit. *)
Definition slot_observation {W Id} mode (ready : Prop)
    (run : local_result Id Id Id -> W -> Prop)
    (post : expression_result Id -> W -> Prop) :=
  let result := λ out : local_result Id Id Id, tagged_exit ObjectValue out.2 in
  match mode with
  | Possible => ∃ out t, run out t ∧ post (result out) t
  | Required => ready ∧ ∀ out t, run out t -> post (result out) t
  end.

Lemma slot_observation_iff {W Id} mode ready
    (run run' : local_result Id Id Id -> W -> Prop) post :
  (∀ out t, run out t <-> run' out t) ->
  (slot_observation mode ready run post <-> slot_observation mode ready run' post).
Proof.
  intros Heq. destruct mode; cbn [slot_observation]; split.
  - intros (out & t & Hrun & Hpost). exists out,t. by apply Heq in Hrun.
  - intros (out & t & Hrun & Hpost). exists out,t. by apply Heq in Hrun.
  - intros [Hr Hpost]. split; first done. intros out t H. by apply Hpost, Heq.
  - intros [Hr Hpost]. split; first done. intros out t H. by apply Hpost, Heq.
Qed.

Section Block.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable b : local_block Name Id.
  Variable omit : list Name.
  Local Notation table := (body_pool (returning b)).
  Local Notation names := (formals (returning b)).
  Local Notation stmt := (body_statement (returning b)).
  Local Notation bs := (initializers b).
  Local Notation source := (evaluate_block (api s)).
  Local Notation checked code xs :=
    (lower_suite table names (length xs) (store_block omit b) = Some code).
  Local Notation body := (suite_effect api model table missing policy s names (store_block omit b)).
  Definition block_progress := stores_ready (api s) table stmt omit names bs.
  Definition block_releases release := releasing api table s stmt omit release names bs.
  Definition block_pins pins := stores_covered api model table missing policy s stmt omit pins names bs.

  (* At this level both interpreters treat dropping a local as a
     silent operation. Subsequent rules check the release relation. *)
  Theorem block_stored code mode xs w post :
    checked code xs ->
    (source mode b xs w post <-> slot_observation mode (block_progress xs w) (body xs w) post).
  Proof.
    intros (_ & Hlen & Hcheck)%lower_suite_valid. destruct mode.
    - exact (stored_possible api model table missing policy s stmt omit post names bs _ _ code w
        (initial_locals names xs Hlen) Hcheck).
    - exact (stored_required api model table missing policy s stmt omit post names bs _ _ code w
        (initial_locals names xs Hlen) Hcheck).
  Qed.

  Variable release : release_action W Id.
  Variable pins : list Id.
  Hypothesis Hquiet : silent_for pins release.

  Theorem block_with_releases code mode xs w post :
    checked code xs -> block_pins pins xs w ->
    (source mode b xs w post <->
      slot_observation mode (block_progress xs w) (block_releases release xs w) post).
  Proof.
    intros Hcheck Hpins. rewrite (block_stored _ _ _ _ _ Hcheck). apply slot_observation_iff.
    intros out t. symmetry. exact (release_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hquiet Hpins out t).
  Qed.

  Variable job : sequential_job (W * option Id) (local_result Id Id Id).
  Variable xs : list Id.
  Variable w : W.
  Hypothesis Hpins : block_pins pins xs w.
  Hypothesis Hjob : job_effect job w None (body xs w) local_pending.

  Theorem release_job_exact out σ :
    job_finishes job (w,None) out σ <->
      ∃ u, block_releases release xs w out u ∧ σ = (u,local_pending out).
  Proof.
    rewrite Hjob. have Hagree := release_agrees _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hquiet Hpins.
    split; intros (u & Hrun & ->); exists u; split; try done; by apply Hagree.
  Qed.

  (* Two independently checked lowerings. On one side Flow keeps its
     lexical slots. The other job can overwrite an existing slot or
     drop a verified temporary before any subsequent callbacks. *)
  Theorem routes_to_job code routes boolean mode post :
    checked code xs -> lower_routine (Flow.from_block b) xs = Some routes ->
    (run_routes (api s) boolean table mode routes (body_inputs xs) w post <->
      slot_observation mode (block_progress xs w)
        (λ out u, block_releases release xs w out u ∧
          job_finishes job (w,None) out (u,local_pending out)) post).
  Proof.
    intros Hcheck Hflow.
    change table with (Flow.table (Flow.from_block b)) at 1.
    rewrite -(compile_routine _ _ _ _ _ _ _ _ Hflow) straight_preserves.
    rewrite (block_with_releases _ _ _ _ _ Hcheck Hpins).
    apply slot_observation_iff. intros out t. split; last by intros [].
    intros Hrun. split; first done. apply release_job_exact. by exists t.
  Qed.
End Block.
