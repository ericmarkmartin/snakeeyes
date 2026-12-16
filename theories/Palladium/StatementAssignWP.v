From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import SequentialWP ExpressionEntry Phases PhaseWP StageJob
  WithTransfer WithWP StatementSlots WithTailRuns WithTailWP StatementAssign.

Section Balance.
  Context {Id : Type} {Σ : gFunctors}.
  Variable hold : Id -> iProp Σ.
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.

  (* No inequality premise separates the old value, the new value,
     or any of the surviving references. *)
  Lemma update_balance place v xs :
    hold v ∗ refs xs ⊣⊢
    refs (LocalStore.values place v xs) ∗ refs (LocalStore.update place v xs).2.
  Proof.
    destruct place as [|[i|]].
    - by rewrite /= right_id comm.
    - exact (slot_balance hold (Some i) (v::xs)).
    - by rewrite /= right_id.
  Qed.
End Balance.

Section Proof.
  Context {State W Id E : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable δ : gname.
  Variable place : LocalStore.site.
  Variable rhs : list Id -> effect W Id E.
  Variable body : local_effect W Id Id E.
  Variable eval : list Id -> sequential_job State (api_result Id E).
  Variable run : list Id -> sequential_job State (local_result Id Id E).
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.
  Local Notation action := (assign_effect place rhs body).

  Lemma update_slots v xs w :
    close_locals hold runtime -∗ hold v -∗ refs xs -∗ runtime w None ==∗
    refs (LocalStore.values place v xs) ∗ runtime w None.
  Proof.
    iIntros "#Hclose Hv Hxs Hw".
    iCombine "Hv Hxs" as "H". iEval (rewrite (update_balance hold place v xs)) in "H".
    iDestruct "H" as "[$ Hdrop]".
    by iApply ("Hclose" with "Hdrop Hw").
  Qed.

  Lemma leave_slots (out : local_result Id Id E) w :
    close_locals hold runtime -∗ refs out.1 -∗ runtime w (local_pending out) ==∗
    refs (LocalStore.leave place out).1 ∗ runtime w (local_pending out).
  Proof.
    iIntros "#Hclose Hrefs Hw". destruct place as [|[i|]]; try by iFrame.
    iApply (wp_write_back runtime hold None out.1 with "Hclose Hrefs Hw").
  Qed.

  (* An unsuccessful evaluation has no assigned value. The changed
     world and the original slots both pass to the exceptional exit.
     After success, release the displaced root before the next call. *)
  Theorem wp_assign xs w :
    close_locals hold runtime -∗
    job_wp δ (eval xs) (acquire_post runtime hold (fixed ∗ refs xs) (rhs xs) w) -∗
    (∀ v u, ⌜rhs xs w (Returned v) u⌝ -∗
      statement_spec runtime hold fixed δ body run (LocalStore.values place v xs) u) -∗
    job_wp δ (assign_job place eval run xs) (statement_post runtime hold fixed action xs w).
  Proof.
    iIntros "#Hclose Hrhs Hnext". iApply wp_stage_job.
    iApply (sequential_wand with "Hrhs"). iIntros ([v|e]) "H".
    - iDestruct "H" as (u Hrhs) "((Hf & Hxs) & Hv & Hu)".
      iApply sequential_update. iMod (update_slots v xs u with "Hclose Hv Hxs Hu") as "[Hxs Hu]".
      iModIntro. iApply (sequential_finish _ _ _ (λ out, |==> statement_post runtime hold fixed
        action xs w out)%I with "[-]"); last by iIntros (out) "H".
      iApply wp_map_job.
      iApply (sequential_wand with "(Hnext [//] Hf Hxs Hu)"). iIntros (current) "H".
      iDestruct "H" as (t Hrun) "(Hf & Hys & Hr & Ht)".
      iMod (leave_slots current t with "Hclose Hys Ht") as "[Hys Ht]".
      iModIntro. iExists t. iSplit.
      + iPureIntro. exists (Returned v),u. split; first done. by exists current.
      + rewrite LocalStore.pending_after. iFrame. by destruct place as [|[|]].
    - iDestruct "H" as (u Hrhs) "((Hf & Hxs) & _ & Hu)".
      iExists u. iFrame. iPureIntro. by exists (Raised e),u.
  Qed.
End Proof.
