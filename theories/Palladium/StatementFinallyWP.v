From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP Phases PhaseWP
  PrimitiveJob StageJob HandlerAssets ManagerAssets StatementSlots WithTailRuns WithTailWP
  StatementFinally.

Section Rule.
  Context {W Id : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Local Notation reason := (api_result Id Id).
  Local Notation output := (local_result Id Id Id).
  Local Notation work := (list Id -> sequential_job (machine_state W Id) output).
  Variable runtime : handler_stack Id -> W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable δ : gname.

  (* On entry a pending error moves to a handler slot. A saved
     return value needs a separate root until cleanup completes.
     The ending transition consumes both loans and reissues exactly
     the chosen return ownership or pending indicator. *)
  Definition finally_control :=
    (□ ∀ s mode (prior : reason) w,
       transfer hold prior -∗ runtime s w (pending prior) -∗
       job_wp δ (primitive_job (begin_finally prior)) (λ _,
         runtime (exit_stack s prior) w None ∗
         ∀ current : output, ∀ u, transfer hold current.2 -∗
           runtime (exit_stack s prior) u (local_pending current) -∗
           job_wp δ (primitive_job (end_finally mode prior current)) (λ out,
             ⌜out = final_slots mode prior current⌝ ∗
             transfer hold out.2 ∗ runtime s u (local_pending out))))%I.

  Variable fixed : iProp Σ.
  Variable mode : cleanup_mode.
  Variable body : local_effect W Id Id Id.
  Variable cleanup : reason -> local_effect W Id Id Id.
  Variable first : work.
  Variable last : reason -> work.

  Lemma wp_finally s xs w :
    finally_control -∗
    statement_spec (runtime s) hold fixed δ body first xs w -∗
    (∀ ys prior u, ⌜body xs w (ys,prior) u⌝ -∗
       statement_spec (runtime (exit_stack s prior)) hold fixed δ
         (cleanup prior) (last prior) ys u) -∗
    statement_spec (runtime s) hold fixed δ (guaranteed mode body cleanup)
      (finally_job mode first last) xs w.
  Proof.
    iIntros "#Hcontrol Hfirst Hcleanup Hf Hxs Hw".
    iApply wp_bind_job. iPoseProof ("Hfirst" with "Hf Hxs Hw") as "H".
    iApply (sequential_wand with "H"). iIntros ([ys prior]) "H".
    iDestruct "H" as (mid Hwork) "(Hf & Hys & Hp & Hmid)".
    iApply wp_bind_job. iPoseProof ("Hcontrol" $! s mode prior mid with "Hp Hmid") as "H".
    iApply (sequential_wand with "H"). iIntros ([]) "[Hmid Hpop]".
    iApply wp_bind_job.
    iPoseProof ("Hcleanup" $! ys prior mid with "[//] Hf Hys Hmid") as "H".
    iApply (sequential_wand with "H"). iIntros (current) "H".
    iDestruct "H" as (u Hr) "(Hf & Hzs & Ha & Hu)".
    iPoseProof ("Hpop" $! current u with "Ha Hu") as "H".
    iApply (sequential_wand with "H"). iIntros (out) "(-> & Hanswer & Hu)".
    iExists u. iFrame. iPureIntro. by exists ys,prior,mid,current.
  Qed.
End Rule.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation graph := (graph_state γ id).
  Local Notation scope := (scope_assets γ η).

  (* In the exceptional case [restore_exit] performs precisely the
     moves required for propagation, suppression or replacement.
     Discarded return roots are released even if they alias a saved
     exception or a different slot in the output. *)
  Lemma choose_roots h s mode prior current :
    transfer hold prior -∗ transfer hold current -∗ graph h (pending current) -∗
    scope (exit_stack s prior) -∗ suspended (frame_ticket η) s prior ==∗
    transfer hold (choose_exit mode prior current) ∗
    graph h (pending (choose_exit mode prior current)) ∗ scope s.
  Proof.
    iIntros "Hprior Hcurrent Hg Hs Hpop".
    destruct prior as [a|e],current as [b|err].
    - destruct mode.
      + iMod (graph_release with "Hg Hcurrent") as "Hg". by iFrame.
      + iMod (graph_release with "Hg Hprior") as "Hg". by iFrame.
    - iMod (graph_release with "Hg Hprior") as "Hg". by destruct mode; iFrame.
    - destruct mode.
      + iMod (graph_release with "Hg Hcurrent") as "Hg".
        iMod (restore_exit γ η h s e (Returned false) with "Hg Hs Hpop") as "[Hg Hs]".
        by iFrame.
      + iMod (restore_exit γ η h s e (Returned true) with "Hg Hs Hpop") as "[Hg Hs]".
        by iFrame.
    - iMod (restore_exit γ η h s e (Raised err) with "Hg Hs Hpop") as "[Hg Hs]".
      by destruct mode; iFrame.
  Qed.

  Context {W : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.

  Theorem managed_finally :
    ⊢ finally_control (managed_runtime γ η δ heap extra) hold δ.
  Proof.
    iIntros "!>" (s mode prior w) "Hprior [(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (begin_finally prior) δ (w,pending prior) with "Ht").
    { by exists tt,(w,None). }
    iIntros ([] τ [_ ->]) "Ht".
    iMod (suspend_exit γ η (heap w) s prior with "Hg Hs") as "(Hg & Hs & Hticket)".
    iModIntro. iSplitL "Ht Hg Hextra Hs"; first by iFrame.
    iIntros (current u) "Hcurrent [(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (end_finally mode prior current) δ (u,local_pending current) with "Ht").
    { exists (final_slots mode prior current),(u,local_pending (final_slots mode prior current)). done. }
    iIntros (out τ (_ & -> & ->)) "Ht".
    iMod (choose_roots (heap u) s mode prior current.2
      with "Hprior Hcurrent Hg Hs Hticket") as "(Hr & Hg & Hs)".
    by iModIntro; iFrame.
  Qed.
End Graph.
