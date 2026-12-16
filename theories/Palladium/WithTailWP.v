From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP ExpressionEntry Phases PhaseWP StageJob ChainJob
  ManagerControl ManagerWP ManagerEntry WithTransfer WithWP StatementSlots WithTail WithTailRuns.

Section Proof.
  Context {State W Slot E : Type} `{Countable Id, !invGS Σ, !ghost_varG Σ State}.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.
  Local Notation outcome := (local_result Id Id E).
  Variable δ : gname.

  (* Code and pool roots are unchanged. Each ordinary local slot
     instead reflects the updates that occurred before control left.
     An escaping exception still returns those slots to the caller. *)
  Definition statement_post (action : local_effect W Id Id E) xs w (out : outcome) :=
    (∃ u, ⌜action xs w out u⌝ ∗ fixed ∗ refs out.1 ∗ transfer hold out.2 ∗
      runtime u (local_pending out))%I.
  Definition statement_spec action (run_code : list Id -> sequential_job State outcome) xs w :=
    (fixed -∗ refs xs -∗ runtime w None -∗
      job_wp δ (run_code xs) (statement_post action xs w))%I.

  Variable old : option nat.
  Variable body next : local_effect W Id Id E.
  Variable jobs : manager_jobs State Id Id E.
  Variable run_body run_next : list Id -> sequential_job State outcome.
  Local Notation release := (job_binding δ (release_job jobs)).
  Local Notation lookup := (job_binding δ (lookup_job jobs)).
  Local Notation enter := (job_binding δ (enter_job jobs)).
  Local Notation start := (enter_binding (capture_binding release lookup) enter release).
  Local Notation exit := (job_binding δ (exit_job jobs)).
  Local Notation test := (job_binding δ (verdict_job jobs)).
  Local Notation restore := (job_binding δ (restore_job jobs)).
  Local Notation leave := (leave_binding release exit test restore).
  Local Notation empty := (λ _ : Id, emp%I).
  Local Notation scoped saved := (run_bound model body next old saved).

  Lemma wp_write_back ys w e :
    close_locals hold runtime -∗ refs ys -∗ runtime w e ==∗
    refs (write_back old ys).1 ∗ runtime w e.
  Proof.
    iIntros "#Hclose Hrefs Hw". iEval (rewrite (slot_balance hold old ys)) in "Hrefs".
    iDestruct "Hrefs" as "[$ Hdrop]". by iApply ("Hclose" with "Hdrop Hw").
  Qed.

  (* The resume proof is needed only at a state reached by a real
     suppression. The continuation receives exactly the slots
     returned by the body, including assignments before its error. *)
  Definition resume_spec saved xs w :=
    (∀ ys r mid t, ⌜body xs w (ys,r) mid⌝ -∗
      ⌜leave_context model saved r mid (Returned Suppressed) t⌝ -∗
      statement_spec next run_next ys t)%I.

  Lemma wp_bound_job saved xs w :
    statement_spec body run_body xs w -∗ resume_spec saved xs w -∗
    leave_spec model runtime hold empty leave -∗ close_locals hold runtime -∗
    hold saved -∗ fixed -∗ refs xs -∗ runtime w None -∗
    job_wp δ (bound_job jobs run_body run_next old (saved,xs)) (statement_post (scoped saved) xs w).
  Proof.
    iIntros "Hbody Hnext #Hleave #Hclose Hsaved Hf Hxs Hw".
    iApply (sequential_finish _ _ _ (λ out, |==> statement_post (scoped saved) xs w out)%I
      with "[-]"); last by iIntros (out) "H".
    iApply wp_map_job. iApply wp_bind_job.
    iApply (sequential_wand with "(Hbody Hf Hxs Hw)"). iIntros ([ys r]) "H".
    iDestruct "H" as (mid Hb) "(Hf & Hys & Hret & Hw)".
    iPoseProof ("Hleave" $! saved r mid with "Hsaved [] Hw") as "Hend"; first by destruct r.
    iApply wp_stage_job. iApply wp_manager_leave.
    iApply (run_wand leave with "Hend"). iIntros (result) "H".
    iDestruct "H" as (t Hl) "[_ Hw]".
    iEval (rewrite (return_balance model hold _ _ _ _ _ Hl)) in "Hret".
    iDestruct "Hret" as "[Hret Hdrop]". destruct result as [[a|]|error].
    - iMod ("Hclose" with "Hdrop Hw") as "Hw".
      iMod (wp_write_back ys with "Hclose Hys Hw") as "[Hys Hw]".
      iModIntro. iExists t. iFrame. iPureIntro.
      by exists ys,r,mid,(Returned (Completed a)),t,(ys,Returned a).
    - iPoseProof ("Hnext" $! ys r mid t with "[//] [//] Hf Hys Hw") as "H".
      iApply (sequential_wand with "H"). iIntros ([zs answer]) "H".
      iDestruct "H" as (u Hn) "(Hf & Hzs & Hout & Hw)".
      iMod (wp_write_back zs with "Hclose Hzs Hw") as "[Hzs Hw]".
      iModIntro. iExists u. iFrame. iPureIntro.
      by exists ys,r,mid,(Returned Suppressed),t,(zs,answer).
    - iMod ("Hclose" with "Hdrop Hw") as "Hw".
      iMod (wp_write_back ys with "Hclose Hys Hw") as "[Hys Hw]".
      iModIntro. iExists t. iFrame. iPureIntro.
      by exists ys,r,mid,(Raised error),t,(ys,Raised error).
  Qed.

  Variable acquire : effect W Id E.
  Variable header : sequential_job State (api_result Id E).
  Local Notation opened := (chain acquire (enter_context model)).
  Local Notation action := (scoped_statement model body next old acquire).

  Theorem wp_scope_job xs w :
    pair_spec runtime hold (enter_context model) start -∗
    (∀ saved v u, ⌜opened w (Returned (saved,v)) u⌝ -∗
      statement_spec body run_body (v::xs) u ∗ resume_spec saved (v::xs) u) -∗
    leave_spec model runtime hold empty leave -∗ close_locals hold runtime -∗
    job_wp δ header (acquire_post runtime hold (fixed ∗ refs xs) acquire w) -∗
    job_wp δ (scope_job jobs run_body run_next old header xs) (statement_post action xs w).
  Proof.
    iIntros "#Hstart Hcases #Hleave #Hclose Hheader".
    iApply wp_stage_job. iApply wp_chain_job.
    iApply (sequential_wand with "Hheader"). iIntros ([x|e]) "H".
    - iDestruct "H" as (mid Ha) "((Hf & Hxs) & Hx & Hw)".
      iApply wp_activation. iApply (run_wand start with "(Hstart Hx Hw)").
      iIntros ([[saved v]|e]) "H".
      + iDestruct "H" as (u Hentry) "((Hs & Hv) & Hw)".
        have Ho : opened w (Returned (saved,v)) u by exists (Returned x),mid.
        iDestruct ("Hcases" $! saved v u with "[//]") as "[Hb Hnext]".
        iPoseProof (wp_bound_job saved (v::xs) u with "Hb Hnext Hleave Hclose Hs Hf [Hv Hxs] Hw")
          as "H"; first by rewrite big_sepL_cons; iFrame.
        iApply (sequential_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (t Hrun) "H". iExists t. iSplit; last done.
        by iPureIntro; exists (Returned (saved,v)),u.
      + iDestruct "H" as (u Hentry) "[_ Hw]". iExists u. iFrame. iPureIntro.
        exists (Raised e),u. split; last done. by exists (Returned x),mid.
    - iDestruct "H" as (u Ha) "((Hf & Hxs) & _ & Hw)".
      iExists u. iFrame. iPureIntro.
      exists (Raised e),u. split; last done. by exists (Raised e),u.
  Qed.
End Proof.
