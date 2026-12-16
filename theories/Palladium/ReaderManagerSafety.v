From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  ContextManager Interop.
From SnakeEyes.Iris Require Import Ownership RootList ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep Phases PhaseWP PhaseRuns
  HandlerAssets ManagerStack ManagerAssets ManagerSimple SavedGlobalModel StatementSlots
  ManagerJobs StatementTrace WithTailWP StatementGraph StatementLink StatementConclusion WithTailRuns HandledProgram HandledSafety
  ReadDuringSafety ReaderRegistry ReaderManager ReaderMethods ReaderManagerRuns.

Local Open Scope nat_scope.

Lemma probe_tag {W} s k f xs (w : W) :
  probe_route s f xs w = NativeEntry k -> k = s.
Proof. unfold probe_route. repeat case_bool_decide; by intros [= <-]. Qed.

Lemma probe_other {W} s f xs (w : W) :
  probe_route s f xs w = OtherEntry ->
  live probe_heap (ExpressionTransition.exit_identity (inspect_fallback f xs)).
Proof. intros _. unfold inspect_fallback. case_bool_decide; [by exists (global_plain [])|apply live_marker]. Qed.

Lemma probe_verdict {W} verdict :
  verdict_ready (probe_config (W:=W) verdict) (λ _,probe_heap).
Proof.
  intros e x w _. split.
  - exists (if Nat.eqb x e then tested_error verdict else Returned false),w. done.
  - intros r u [-> ->]. split; first done.
    destruct (Nat.eqb x e), verdict; try done. by exists (global_plain []).
Qed.

Lemma probe_arguments {W} (impl : scope_reader W) verdict s :
  exit_inputs_ready (λ _,probe_heap) (probe_model impl verdict s) 12.
Proof.
  intros w [x|e] Hlive.
  - change (Forall (live probe_heap) [12;12;12]). apply check_roots_exact. by vm_compute.
  - change (Forall (live probe_heap) [16;e;12]).
    constructor; first by exists (global_plain []).
    constructor; first done. constructor; [by exists (global_plain [])|done].
Qed.

Section Rule.
  Context {W : Type} `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state W nat)}.
  Variable impl : scope_reader W.
  Variable valid : W -> Prop.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation heap := (λ _ : W,probe_heap).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Hypothesis Hwp : ∀ s v err Φ, valid v -> token (v,err) -∗
    (token (v,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (impl s) Φ.

  Lemma probe_wp verdict t work old w :
    ⊢ statement_spec (managed_runtime γ η δ heap extra t) (root γ)
      (list_roots γ (fixed_slots 66 probe_table)) δ (probe_action impl verdict t)
      (probe_job impl verdict t) (probe_inputs work old) w.
  Proof.
    apply (reader_statement impl valid γ η δ heap probe_route probe_methods probe_ready
      probe_tag (λ _,ex_intro _ (global_plain []) eq_refl) probe_other Hrun Hwp
      (probe_config verdict) t probe_table 66 probe_names probe_source probe_ops (probe_inputs work old) w).
    - apply probe_checked.
    - apply probe_sites.
    - apply probe_arguments.
    - done.
    - by intros.
    - intros. by exists (global_plain []).
    - apply probe_verdict.
  Qed.
End Rule.

Definition probe_live t work old caller :=
  Forall (live probe_heap) (work :: old :: caller ++ handled_ids t).

Section Verification.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable w : W.
  Variable verdict : probe_truth.
  Variable t : handler_stack nat.
  Variable work old : nat.
  Variable caller : list nat.
  Local Notation xs := (probe_inputs work old).
  Local Notation heap := (λ _ : W,probe_heap).
  Local Notation answer := (probe_result verdict t work).
  Local Notation fixed := (fixed_slots 66 probe_table).
  Local Notation Σ := (inspect_resources W).

  Local Notation outcome := (local_result nat nat nat).
  Local Notation run := (list nat -> sequential_job (machine_state W nat) outcome)%type.
  Definition probe_safety (body : run) :=
    let task := body xs in
    job_finishes task (w,None) answer (w,local_pending answer) ∧
    adequate (Λ:=sequential_language (job_machine task)) NotStuck (job_start task) (w,None)
      (statement_observation t heap caller fixed answer w).
  Definition probe_safe := probe_safety (probe_job impl verdict t).

  Lemma probe_conclude (valid : W -> Prop) (body : run) (action : local_effect W nat nat nat) :
    valid w -> probe_live t work old caller ->
    transition_at (action xs) w answer w ->
    job_effect (body xs) w None (action xs w) local_pending ->
    (∀ `{!invGS Σ} γ η δ, ⊢ statement_spec
      (managed_runtime γ η δ heap (λ v,⌜valid v⌝%I) t)
      (root γ) (list_roots γ fixed) δ action body xs w) ->
    probe_safety body.
  Proof.
    intros Hv Hlive Hprecise Hsteps Htyped. split.
    - by apply (statement_conclusion _ _ _ _ _ Hprecise Hsteps).
    - apply (statement_safe_result _ _ _ _ _ _ _ _ _ Hprecise).
      apply (statement_graph_safe t heap caller fixed xs action (body xs) w Σ
        (λ _ v, ⌜valid v⌝%I) []).
      + exact probe_closed.
      + change (Forall (live probe_heap)
          (66 :: 60 :: work :: old :: caller ++ handled_ids t)).
        constructor; first by exists (global_plain []).
        constructor; first by exists (ObjectRecord 61 Ordinary ∅ []). exact Hlive.
      + by iIntros (γ) "_ _ _".
      + intros Hinv γ η δ. exact (Htyped Hinv γ η δ).
  Qed.

  Variable valid : W -> Prop.
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Local Notation token δ := (machine_token (Σ:=Σ) (W:=W) (Id:=nat) δ).
  Hypothesis Hwp : ∀ `{!invGS Σ} δ s v err Φ, valid v -> token δ (v,err) -∗
    (token δ (v,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (impl s) Φ.

  (* The old local is relinquished at write-back. A separately
     retained copy in caller, if any, survives every exit. *)
  Theorem probe_verified :
    valid w -> probe_live t work old caller -> probe_safe.
  Proof.
    intros Hv Hlive. apply (probe_conclude valid _ (probe_action impl verdict t) Hv Hlive).
    - apply (probe_exact impl w (Hrun w Hv)).
    - apply probe_runs.
    - intros Hinv γ η δ. exact (probe_wp impl valid γ η δ Hrun (Hwp δ) verdict t work old w).
  Qed.
End Verification.

Theorem logical_manager_read t verdict work old caller :
  probe_live t work old caller -> probe_safe logical_reader tt verdict t work old caller.
Proof.
  intros Hlive. apply (probe_verified _ _ _ _ _ _ _ (λ _,True)); try done.
  - intros. apply logical_reader_exact.
  - intros. apply logical_reader_wp.
Qed.

Example probed_results :
  probe_result AcceptError observed_outer 56 = ([60;56;17],Returned 17) ∧
  probe_result DeclineError observed_outer 56 = ([60;56;17],Raised 13) ∧
  probe_result FailTruth observed_outer 56 = ([60;56;17],Raised 16) ∧
  probe_result FailTruth observed_outer 55 = ([60;55;17],Returned 6).
Proof. by repeat split. Qed.
