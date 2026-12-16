From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP Phases PhaseWP PrimitiveJob
  StageJob HandlerAssets ManagerAssets StatementSlots WithTailRuns WithTailWP StatementRecovery.

Section Rule.
  Context {W Id : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Local Notation work := (sequential_job (machine_state W Id) (local_result Id Id Id)).
  Local Notation active t e := (push_frame (Some e) t).
  Variable runtime : handler_stack Id -> W -> option Id -> iProp Σ.
  Variable δ : gname.

  (* The handler owns a single-use continuation for restoring its
     caller's stack on either sort of exit. It receives the world
     after failure, with no pending exception. *)
  Definition recovery_control :=
    (□ ∀ s e w, runtime s w (Some e) -∗
       job_wp δ (primitive_job (catch_indicator e)) (λ _,
         runtime (active s e) w None ∗
         ∀ out : local_result Id Id Id, ∀ u, runtime (active s e) u (local_pending out) -∗
           job_wp δ (primitive_job (leave_indicator out)) (λ final,
             ⌜final = out⌝ ∗ runtime s u (local_pending out))))%I.

  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable body : local_effect W Id Id Id.
  Variable handler : Id -> local_effect W Id Id Id.
  Variable protected : list Id -> work.
  Variable recover : Id -> list Id -> work.

  Lemma wp_attempt s xs w :
    recovery_control -∗
    statement_spec (runtime s) hold fixed δ body protected xs w -∗
    (∀ ys e u, ⌜body xs w (ys,Raised e) u⌝ -∗
      statement_spec (runtime (active s e)) hold fixed δ (handler e) (recover e) ys u) -∗
    statement_spec (runtime s) hold fixed δ (attempt body handler)
      (attempt_job protected recover) xs w.
  Proof.
    iIntros "#Hcontrol Hfirst Hhandler Hf Hxs Hw".
    iApply wp_stage_job. iPoseProof ("Hfirst" with "Hf Hxs Hw") as "H".
    iApply (sequential_wand with "H"). iIntros ([ys [v|e]]) "H".
    - iDestruct "H" as (u Hrun) "(Hf & Hys & Hv & Hu)". iExists u. iFrame.
      iPureIntro. by exists ys,(Returned v),u.
    - iDestruct "H" as (u Hrun) "(Hf & Hys & _ & Hu)".
      iApply wp_bind_job. iPoseProof ("Hcontrol" $! s e u with "Hu") as "H".
      iApply (sequential_wand with "H"). iIntros ([]) "[Hu Hpop]".
      iApply wp_bind_job.
      iPoseProof ("Hhandler" $! ys e u with "[//] Hf Hys Hu") as "H".
      iApply (sequential_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (t Hreply) "(Hf & Hout & Hr & Ht)".
      iPoseProof ("Hpop" $! out t with "Ht") as "H".
      iApply (sequential_wand with "H"). iIntros (final) "[-> Ht]".
      iExists t. iFrame. iPureIntro. by exists ys,(Raised e),u.
  Qed.
End Rule.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.

  (* Entry moves one indicator root into the handled slot. Popping
     releases that root only, so a newly pending instance survives
     even if it is identical to the caught one. *)
  Theorem managed_recovery :
    ⊢ recovery_control (managed_runtime γ η δ heap extra) δ.
  Proof.
    iIntros "!>" (s e w) "[(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (catch_indicator e) δ (w,Some e) with "Ht").
    { by exists tt,(w,None). }
    iIntros ([] τ [_ ->]) "Ht".
    iMod (enter_handler γ id η (heap w) s e with "[$Hg $Hs]") as "[[Hg Hs] Hticket]".
    iModIntro. iSplitL "Ht Hg Hextra Hs"; first by iFrame.
    iIntros (out u) "[(Ht & Hg & Hextra) Hs]".
    iApply (wp_primitive (leave_indicator out) δ (u,local_pending out) with "Ht").
    { by exists out,(u,local_pending out). }
    iIntros (r τ (_ & -> & ->)) "Ht".
    iMod (pop_handler γ id η (heap u) s (local_pending out) (Some e)
      with "[$Hg $Hs] Hticket") as "[Hthread He]".
    iMod (release_exception_ref _ _ _ _ _ _ (Some e) with "Hthread He") as "[Hg Hs]".
    by iModIntro; iFrame.
  Qed.
End Graph.
