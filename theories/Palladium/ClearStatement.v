From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors ExceptionFields Result Effects
  ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership RootList Reference ExceptionFields Size ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP ExpressionTransition
  HandlerAssets Phases PhaseWP StageJob ManagerAssets StatementSlots WithTailRuns
  CaptureReport CaptureGraph CaptureStatement CatchHeap CatchHeapWP CatchProgram
  CatchReport ClearContext ClearAfter.

Section Client.
  Context {S : Type}.
  Variable project : S -> link_world.
  Variable allowed : S -> Prop.
  Variable answer : local_result nat nat nat.
  Variable w : link_world.
  Definition before_clear := reported project allowed catch_fields (Link ContextLink) answer w.
  Definition cleared_report (r : reported_result nat) u :=
    r = (answer,capture_packet catch_fields (Link ContextLink) w (local_pending answer)) ∧
    project u = after_clear w r ∧ allowed u.

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat), !invGS Σ,
    !ghost_varG Σ (machine_state S nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable fixed : list nat.
  Variable resources : S -> iProp Σ.
  Local Notation scope := (scope_assets γ η catch_scope).
  Local Notation rt := (managed_runtime γ η δ (λ s,catch_heap (project s)) resources catch_scope).
  Local Notation visible := (report_runtime γ δ project allowed catch_heap
    (λ w, (catch_extra γ w ∗ scope)%I)).
  Local Notation machine := (machine_state S nat).

  Definition client_result (test : reported_result nat -> S -> Prop) (r : reported_result nat) :=
    (∃ u, ⌜test r u⌝ ∗ list_roots γ (report_slots fixed r) ∗
       completion_resources (root γ) (report_output r) ∗ rt u (pending (report_output r)))%I.

  Theorem clear_statement_wp (read : sequential_job machine (reported_result nat))
      (clear : nat -> sequential_job machine unit) :
    (∀ e, local_pending answer = Some e -> instance_of (view clearing_fields) w e = Some e) ->
    (∀ u, allowed u -> resources u ⊣⊢ catch_extra γ (project u)) ->
    clears_context δ project allowed clear ->
    job_wp δ read (client_result before_clear) -∗
    job_wp δ (clear_after read clear) (client_result cleared_report).
  Proof.
    iIntros (Hinstance Hresources Hclear) "Hread".
    iApply wp_stage_job. iApply (sequential_wand with "Hread").
    iIntros (r) "H".
    iDestruct "H" as (s [-> [Hs Hallow]]) "(Hslots & Hret & Hw)".
    unfold cleared_report. destruct answer as [xs [v|e]].
    - iExists s. by iFrame.
    - have He := Hinstance e eq_refl. iApply wp_map_job.
      iDestruct "Hw" as "[(Ht & Hg & Hextra) Hscope]".
      iEval (rewrite (Hresources s Hallow)) in "Hextra".
      iAssert (visible w None) with "[Ht Hg Hextra Hscope]" as "Hv".
      { iExists s. rewrite -Hs. by iFrame. }
      iPoseProof (clear_field_wp δ project allowed clear γ scope Hclear) as "#Hclear".
      iPoseProof ("Hclear" $! e tt e e None w None with "[//] [$Hret //] [//] Hv") as "H".
      iApply (sequential_wand with "H"). iIntros ([]) "[[_ Hret] H]".
      iDestruct "H" as (after Hstep) "Hu".
      apply clear_field_exact in Hstep; last done. subst after.
      iDestruct "Hu" as (u [Hu Hvalid]) "(Ht & Hg & Hextra & Hscope)".
      iExists u. iSplit; first done. iFrame "Hslots Hret".
      rewrite /managed_runtime /physical /graph_runtime (Hresources u Hvalid) Hu. by iFrame.
  Qed.
End Client.
