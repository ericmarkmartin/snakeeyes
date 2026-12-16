From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes ContextManager
  Interop CallExecution.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Execution Binding HandlerAssets StackWP
  Phases PhaseWP PhaseRuns ExpressionFrame FrameControl Segment InlineExpression
  ManagerStack ManagerAssets ManagerSimpleWP DirectManagers ScopeLoan SavedGlobalModel
  StatementSlots WithTailWP StatementRaise StatementRaiseWP StatementCheck StatementGraph StatementLink
  JobFrame NativeFrame HandledRead HandledTask HandledProgram ReadDuring ReaderRegistry.

Local Open Scope nat_scope.

Section Verified.
  Context {W : Type} `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state W nat)}.
  Variable impl : scope_reader W.
  Variable valid : W -> Prop.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation heap := (λ _ : W,inspect_heap).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Local Notation state := (managed_runtime γ η δ heap extra).
  Hypothesis Hrun : ∀ w, valid w -> exact_reads impl w.
  Hypothesis Hwp : ∀ t w err Φ, valid w -> token (w,err) -∗
    (token (w,err) -∗ Φ (visible_handler t)) -∗ job_wp δ (impl t) Φ.

  Lemma reader_selected (s k : handler_stack nat) g xs (v : W) :
    choose_reader s g xs v = NativeEntry k -> k = s.
  Proof. intros Hsel. unfold choose_reader in Hsel. repeat case_bool_decide; by simplify_eq. Qed.

  Lemma reader_other (s : handler_stack nat) g xs (v : W) :
    choose_reader s g xs v = OtherEntry -> live inspect_heap (ExpressionTransition.exit_identity (inspect_fallback g xs)).
  Proof. intros _. unfold inspect_fallback. case_bool_decide; by exists (global_plain []). Qed.

  Theorem read_linked t :
    ⊢ call_spec (stack_semantics (read_stack impl t))
      (physical δ (graph_runtime heap γ id (λ v _,visible_scope γ η extra t v)))
      (root γ) (stack_call (read_stack impl t) δ).
  Proof.
    exact (reader_registry impl valid γ η δ heap choose_reader inspect_frame inspect_checked_at
      reader_selected (λ _,ex_intro _ (global_plain []) eq_refl) reader_other Hrun Hwp t).
  Qed.

  Theorem read_during_wp t replace work reader cleanup w :
    list_roots γ (fixed_slots (observed_identity replace) observed_pool) -∗
    list_roots γ (observed_locals work reader cleanup) -∗ state t w None -∗
    job_wp δ (read_job impl t replace (observed_locals work reader cleanup))
      (statement_post (state t) (root γ)
        (list_roots γ (fixed_slots (observed_identity replace) observed_pool))
        (read_terms impl t (observed_source replace)) (observed_locals work reader cleanup) w).
  Proof.
    iIntros "Hf Hxs Hw".
    iApply (reader_statement impl valid γ η δ heap choose_reader inspect_frame inspect_checked_at
      reader_selected (λ _,ex_intro _ (global_plain []) eq_refl) reader_other Hrun Hwp read_config t observed_pool (observed_identity replace)
      observed_names (observed_source replace) (observed_code replace)
      (observed_locals work reader cleanup) w with "Hf Hxs Hw").
    - apply observed_checked.
    - apply observed_sites.
    - intros s. apply direct_exit_inputs; intros; by exists (global_plain []).
    - done.
    - by intros.
    - intros. by exists (global_plain []).
    - apply declining_verdict.
  Qed.
End Verified.
