From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Lockstep SequentialWP Phases PhaseWP
  PhaseRuns PrimitiveJob HandlerAssets StatementSlots StatementGraph StatementLink
  StatementConclusion WithTailRuns SavedGlobalModel HandledRead HandledProgram HandledSafety
  ReadDuring ReadDuringRuns ReadDuringWP.

Local Open Scope nat_scope.

Definition observing_live s work reader cleanup :=
  Forall (live inspect_heap) ([work;reader;cleanup] ++ handled_ids s).

Lemma observing_inputs s replace work reader cleanup :
  observing_live s work reader cleanup ->
  Forall (live inspect_heap)
    ((fixed_slots (observed_identity replace) observed_pool ++ observed_locals work reader cleanup)
      ++ handled_ids s).
Proof.
  intros Hl. change (Forall (live inspect_heap) (work :: reader :: cleanup :: handled_ids s)) in Hl.
  rewrite !Forall_cons in Hl.
  destruct Hl as (Hwork & Hreader & Hcleanup & Hsaved).
  change (Forall (live inspect_heap)
    (observed_identity replace :: work :: 53 :: reader :: cleanup :: handled_ids s)).
  rewrite !Forall_cons. repeat split; try done.
  - exists (global_plain []). by destruct replace.
  - by exists (global_plain [54]).
Qed.

Section Program.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable w : W.
  Variable s : handler_stack nat.
  Variable replace : bool.
  Variable work reader cleanup : nat.
  Local Notation xs := (observed_locals work reader cleanup).
  Local Notation answer := (observed_result replace s work reader cleanup).
  Local Notation fixed := (fixed_slots (observed_identity replace) observed_pool).
  Local Notation heap := (λ _ : W,inspect_heap).
  Local Notation job := (read_job impl s replace xs).
  Local Notation Σ := (inspect_resources W).

  Definition observed_safe :=
    job_finishes job (w,None) answer (w,local_pending answer) ∧
    adequate (Λ:=sequential_language (job_machine job)) NotStuck (job_start job) (w,None)
      (statement_observation s heap [] fixed answer w).

  Variable valid : W -> Prop.
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Local Notation token δ := (machine_token (Σ:=Σ) (W:=W) (Id:=nat) δ).
  Hypothesis Hwp : ∀ `{!invGS Σ} δ t v err Φ, valid v -> token δ (v,err) -∗
    (token δ (v,err) -∗ Φ (visible_handler t)) -∗ job_wp δ (impl t) Φ.

  Theorem read_during_safe :
    valid w -> observing_live s work reader cleanup -> observed_safe.
  Proof.
    intros Hv Hlive. split.
    - by apply (read_completions impl work reader cleanup w (Hrun w Hv)).
    - apply (statement_safe_result _ _ _ _ _ _ _ _ _
        (observed_exact impl work reader cleanup w (Hrun w Hv) s replace)).
      apply (statement_graph_safe s heap [] fixed xs _ job w Σ
        (λ _ v, ⌜valid v⌝%I) []).
      + exact inspect_closed.
      + by apply observing_inputs.
      + by iIntros (γ) "_ _ _".
      + intros Hinv γ η δ. apply (read_during_wp impl valid γ η δ Hrun (Hwp δ)).
  Qed.
End Program.

Definition logical_reader : scope_reader unit :=
  λ s,read_current_job (λ _,s).

Lemma logical_reader_exact w : exact_reads logical_reader w.
Proof. intros s x u. rewrite /logical_reader read_current_run. naive_solver. Qed.

Lemma logical_reader_wp `{!invGS Σ, !ghost_varG Σ (machine_state unit nat)} δ s w err Φ :
  machine_token δ (w,err) -∗
  (machine_token δ (w,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (logical_reader s) Φ.
Proof.
  iIntros "Ht H". iApply (wp_primitive _ _ (w,err) with "Ht").
  { by exists (visible_handler s),(w,err). }
  iIntros (x τ [-> ->]) "Ht". iModIntro. by iApply "H".
Qed.

Theorem logical_scope_verified s replace work reader cleanup :
  observing_live s work reader cleanup ->
  observed_safe logical_reader tt s replace work reader cleanup.
Proof.
  intros Hlive. apply (read_during_safe _ _ _ _ _ _ _ (λ _,True)); try done.
  - intros. apply logical_reader_exact.
  - intros. apply logical_reader_wp.
Qed.

(* The return statement in cleanup sees the outer exception after
   handler recovery. If the handler itself raises, cleanup sees the
   new pending exception temporarily installed as the active one. *)
Definition observed_outer := Handlers (Some 17) [None; Some 13].
Example cleanup_reads :
  observed_result false observed_outer 56 52 52 = ([56;53;52;52],Returned 13) ∧
  observed_result true observed_outer 56 52 52 = ([56;53;52;52],Returned 17) ∧
  observed_result true observed_outer 56 56 52 = ([56;53;56;52],Returned 13) ∧
  observed_result false observed_outer 56 56 52 = ([56;53;56;52],Raised 13) ∧
  observed_result false observed_outer 55 56 52 = ([55;53;56;52],Returned 6) ∧
  observed_result true (Handlers None []) 56 52 52 = ([56;53;52;52],Returned 12).
Proof. by repeat split. Qed.
