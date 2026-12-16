From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP ExpressionEntry Phases PhaseWP StageJob
  HandlerAssets ManagerAssets WithTransfer StatementSlots WithTailRuns WithTailWP CatchSlot.

Section Slot.
  Context {W Id : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  (* The name may be overwritten while the original exception remains
     active. Allocate a distinct reference for the local. *)
  Definition handled_access e :=
    (□ ∀ w, runtime w None ==∗ runtime w None ∗ hold e)%I.

  Variable fixed : iProp Σ.
  Variable δ : gname.
  Variable body : local_effect W Id Id Id.
  Variable run : list Id -> sequential_job (machine_state W Id) (local_result Id Id Id).

  Lemma wp_arm slot e xs w :
    handled_access e -∗ close_locals hold runtime -∗
    statement_spec runtime hold fixed δ body run (arm_inputs slot e xs) w -∗
    statement_spec runtime hold fixed δ (arm_effect slot e body) (arm_job slot e run) xs w.
  Proof.
    iIntros "#Haccess #Hclose Hbody". destruct slot; last done.
    iIntros "Hf Hxs Hw". iApply sequential_update.
    iMod ("Haccess" with "Hw") as "[Hw He]". iModIntro.
    iApply (sequential_finish _ _ _ (λ out, |==> statement_post runtime hold fixed
      (arm_effect true e body) xs w out)%I with "[-]"); last by iIntros (out) "H".
    iApply wp_map_job.
    iPoseProof ("Hbody" with "Hf [He Hxs] Hw") as "H".
    { rewrite /arm_inputs big_sepL_cons. by iFrame. }
    iApply (sequential_wand with "H"). iIntros ([ys r]) "H".
    iDestruct "H" as (u Hrun) "(Hf & Hys & Hr & Hu)".
    iMod (wp_write_back runtime hold None ys with "Hclose Hys Hu") as "[Hys Hu]".
    iModIntro. iExists u. iFrame. iPureIntro. by exists (ys,r).
  Qed.
End Slot.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.

  Lemma managed_access γ η δ (heap : W -> object_heap Id) extra s e :
    visible_handler s = Some e ->
    ⊢ handled_access (managed_runtime γ η δ heap extra s) (root γ) e.
  Proof.
    intros Hvis. iIntros "!>" (w) "[(Ht & Hg & Hextra) Hs]".
    iMod (copy_handled γ id η (heap w) s None with "[$Hg $Hs]") as "[[Hg Hs] He]".
    rewrite Hvis. by iModIntro; iFrame.
  Qed.
End Graph.
