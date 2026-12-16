From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack ContextManager
  Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ExceptionStack ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Phases PhaseWP HandlerAssets StackWP
  ExpressionTransition FrameControl FrameSteps Segment InlineExpression JobFrame ScopeLoan
  ManagerAssets ManagerStack ManagerSimple ManagerSimpleWP WithTailWP StatementSlots
  StatementCheck StatementGraph StatementLink StatementRaise StatementRaiseWP HandledProgram
  ReaderRegistry ReaderManager ReaderManagerSafety VerdictWP CheckedVerdict CheckedManager.

Local Open Scope nat_scope.

Lemma check_tag {W} t k f xs (w : W) : check_route t f xs w = NativeEntry k -> k = t.
Proof. unfold check_route. repeat case_bool_decide; by intros [= <-]. Qed.

Lemma check_other {W} s f xs (w : W) :
  check_route s f xs w = OtherEntry -> live probe_heap (exit_identity (inspect_fallback f xs)).
Proof.
  intros _. unfold inspect_fallback. case_bool_decide;
    [by exists (SavedGlobalModel.global_plain [])|apply live_marker].
Qed.

Lemma check_inputs {W} (impl : scope_reader W) mode s :
  exit_inputs_ready (λ _,probe_heap) (test_model impl mode s) 12.
Proof.
  intros w [x|e] Hlive.
  - change (Forall (live probe_heap) [12;12;12]). apply check_roots_exact. by vm_compute.
  - change (Forall (live probe_heap) [70;e;12]).
    constructor; first by eexists. constructor; first done. constructor; [by eexists|done].
Qed.

Section Rule.
  Context {W : Type} `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state W nat)}.
  Variable impl : scope_reader W.
  Variable mode : check_body.
  Variable valid : W -> Prop.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation heap := (λ _ : W,probe_heap).
  Local Notation token := (machine_token (W:=W) (Id:=nat) δ).
  Local Notation extra := (λ w, (⌜valid w⌝%I : iProp Σ)).
  Local Notation loan := (visible_scope γ η extra).
  Local Notation core t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation p := (check_stack impl mode).
  Hypothesis Hrun : ∀ v, valid v -> exact_reads impl v.
  Hypothesis Hwp : ∀ s v err Φ, valid v -> token (v,err) -∗
    (token (v,err) -∗ Φ (visible_handler s)) -∗ job_wp δ (impl s) Φ.

  Lemma check_registry t :
    ⊢ call_spec (stack_semantics (p t)) (physical δ (core t)) (root γ) (stack_call (p t) δ).
  Proof.
    apply (reader_registry impl valid γ η δ heap check_route (check_frames mode)
      (check_ready mode) check_tag (λ _,ex_intro _ _ eq_refl) check_other Hrun Hwp).
  Qed.

  (* The truth callback borrows the same handler scope as the exit
     method. It uses its own checked frames and the same reader. *)
  Lemma check_verdict_wp s :
    ⊢ scoped_test_spec (test_model impl mode s) managed (root γ) s
      (job_binding δ (test_code impl mode s)).
  Proof.
    iApply (scoped_test_call p known_slot as_boolean 16 γ η δ heap extra
      (λ _,ex_intro _ _ eq_refl) _ _ (loan_scope γ η extra)).
    - intros x f w Hf _. unfold known_slot in Hf.
      destruct (Nat.eqb x 13); last by destruct (Nat.eqb x 12).
      injection Hf as <-. by eexists.
    - done.
    - iIntros "!>" (t). iApply check_registry.
  Qed.

  Theorem tested_wp t xs w :
    length xs = 3 ->
    ⊢ statement_spec (managed t) (root γ) (list_roots γ (fixed_slots 66 probe_table)) δ
      (tested_action impl mode t) (tested_job impl mode t) xs w.
  Proof.
    intros Hlen. have Hparameters := probe_checked.
    rewrite -Hlen in Hparameters.
    iIntros "Hf Hxs Hw".
    iApply (link_statement_using (probe_stack impl) t inspect_api
      (frame_participant inspect_api probe_methods) (single_segment inspect_api probe_methods)
      (λ _,job_participant (methods_by_key impl) id) probe_table 66 γ η δ heap extra
      probe_names probe_source probe_ops xs w _ _ (loan_scope γ η extra) probe_route
      (test_profile impl mode) (test_code impl mode) inactive_unavailable
      with "[] [] [] [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - done.
    - apply (services_scoped _ _ _ _ _ _ _ _ _ _ _ _ _ false); first discriminate.
      + by apply parameters_valid in Hparameters as (_ & _ & H).
      + apply probe_sites.
    - apply check_inputs.
    - iApply no_inactive_control.
    - iIntros "!>" (s). iApply (reader_registry impl valid γ η δ heap probe_route probe_methods
        probe_ready probe_tag (λ _,ex_intro _ _ eq_refl) probe_other Hrun Hwp).
    - iIntros "!>" (s). iApply stack_lookup_direct.
      + done.
      + by intros.
      + intros. by eexists.
    - iIntros "!>" (s). iApply check_verdict_wp.
  Qed.
End Rule.
