From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing Interop CallStack
  Participants CallExecution OpenExecution.
From SnakeEyes.Iris Require Import Ownership RootList GraphBootstrap Collection Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionEval
  ExpressionEffects ExpressionFrame FrameSteps Block BlockCheck BlockControl
  BlockRuns Lockstep Phases PhaseRuns StackWP HeldCalls HeldGraph HeldLower HeldObservation
  HeldOrigins HeldShape.

Section Runs.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable xs : list Id.
  Variable x : Id.
  Variable calls : list (Held.request Id).

  Lemma prepared_block rule (valid : W -> Prop) (b : local_block Name Id) invoke w out t :
    CallPlan.faithful rule invoke valid -> valid w ->
    CallPlan.prepare rule b xs = Some (x,calls) ->
    block_execution b (replace_calls api invoke) xs w out t <->
    ∃ saved, Held.execute invoke x calls [] w (saved,out) t.
  Proof.
    intros Hrule Hw Hplan. destruct (prepared_compiles _ _ _ _ Hplan) as [program Hcode].
    apply object_block_iff in Hcode as [Hlower _].
    rewrite /block_execution (CallPlan.specialized (replace_calls api invoke) _ _ _ _ Hrule
      _ _ _ _ w Hw Hplan) observe_possible.
    split.
    - intros [_ ([saved r] & u & Hexec & He & ->)].
      exists saved. destruct out,r; inversion He; subst; done.
    - intros (saved & Hexec). split; first by exists program.
      by exists (saved,out),t.
  Qed.

  Lemma plan_block (b : local_block Name Id) invoke w out t :
    CallPlan.lower b xs = Some (x,calls) ->
    block_execution b (replace_calls api invoke) xs w out t <->
    ∃ saved, Held.execute invoke x calls [] w (saved,out) t.
  Proof. apply (prepared_block CallPlan.none _ _ _ _ _ _ (CallPlan.none_faithful _) I). Qed.

  Context {Frame Native C K : Type}.
  Variable bodies : Frame -> local_block Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation python := (block_participant api bodies).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).

  (* Every nested dispatch takes place in exactly the same registry
     on both sides, including recursive calls back into this block. *)
  Theorem prepared_execution rule (valid : W -> Prop) key f w out t :
    CallPlan.faithful rule (call m) valid -> valid w ->
    CallPlan.prepare rule (bodies key) xs = Some (x,calls) ->
    enter m (PythonFrame key) f xs w out t <->
      ∃ saved, job_finishes (Held.job p x calls []) (w,None) (saved,out) (t,pending out).
  Proof.
    intros Hrule Hw Hplan. rewrite executed_block (prepared_block _ _ _ _ _ _ _ Hrule Hw Hplan).
    split; intros (saved & H); exists saved.
    - apply Held.job_exact. by exists t.
    - by apply Held.job_exact in H as (u & Hrun & [= ->]).
  Qed.

  Theorem plan_execution key f w out t :
    CallPlan.lower (bodies key) xs = Some (x,calls) ->
    enter m (PythonFrame key) f xs w out t <->
      ∃ saved, job_finishes (Held.job p x calls []) (w,None) (saved,out) (t,pending out).
  Proof. apply (prepared_execution CallPlan.none _ _ _ _ _ _ (CallPlan.none_faithful _) I). Qed.
End Runs.

Section Ownership.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id}.
  Variable p : procedures W Id Id Frame Native C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable extra : object_names -> W -> option Id -> iProp Σ.
  Variable api : expression_runtime W Id.
  Variable b : local_block Name Id.
  Variable xs : list Id.
  Variable x : Id.
  Variable calls : list (Held.request Id).
  Local Notation rt γ := (graph_runtime heap γ id (extra γ)).
  Local Notation client := (Held.job p x calls []).
  Local Notation machine := (job_machine client).
  Local Notation pins := (caller_roots b xs).

  (* The compiler's origin proof supplies the full set of argument
     loans. Keep unused inputs too, since releasing them might have
     observable effects at a callback. *)
  Theorem prepared_graph_safe rule (valid : W -> Prop) w reserve :
    CallPlan.faithful rule (call m) valid -> valid w ->
    CallPlan.prepare rule b xs = Some (x,calls) ->
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ pins) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (physical δ (rt γ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=sequential_language machine) NotStuck (job_start client) (w,None)
      (λ out σ, held_exit m heap pins x calls w out σ ∧
        block_execution b (replace_calls api (call m)) xs w out.2 σ.1).
  Proof.
    intros Hrule Hw Hplan Hclosed Hlive Hinit Hlink.
    pose proof (held_graph_safe p m heap Σ extra x calls pins w reserve
      Hclosed Hlive (prepared_origins _ _ _ _ _ Hplan) Hinit Hlink) as Hsafe.
    destruct Hsafe as [Hdone Hsteps]. constructor; last done.
    intros threads σ [saved r] Hrun. destruct (Hdone threads _ _ Hrun) as (He & Hr & Hsweep).
    split; first by split; [done|split].
    apply (prepared_block api xs x calls _ _ _ _ _ _ _ Hrule Hw Hplan).
    by exists saved.
  Qed.

  Theorem plan_graph_safe w reserve :
    CallPlan.lower b xs = Some (x,calls) ->
    heap_closed (heap w) -> Forall (live (heap w)) (reserve ++ pins) ->
    (∀ γ, group_facts γ (records (heap w)) -∗ prior_retirements γ (heap w) -∗
      list_roots γ reserve ==∗ extra γ w None) ->
    (∀ `{!invGS Σ} γ δ, ⊢ call_spec m (physical δ (rt γ)) (root γ) (stack_call p δ)) ->
    adequate (Λ:=sequential_language machine) NotStuck (job_start client) (w,None)
      (λ out σ, held_exit m heap pins x calls w out σ ∧
        block_execution b (replace_calls api (call m)) xs w out.2 σ.1).
  Proof. apply (prepared_graph_safe CallPlan.none _ _ _ (CallPlan.none_faithful _) I). Qed.
End Ownership.
