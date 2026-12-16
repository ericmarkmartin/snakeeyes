From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import SequentialWP ExpressionEntry Phases PhaseWP
  ChainJob ManagerControl ManagerWP WithTransfer.

Section With.
  Context {W Slot State E : Type} `{Countable Id, !invGS Σ, !ghost_varG Σ State}.
  Variable model : context_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable locals : iProp Σ.
  Variable acquire : effect W Id E.
  Variable body : Id -> effect W Id E.
  Variable jobs : manager_jobs State Id Id E.
  Variable δ : gname.
  Local Notation release := (job_binding δ (release_job jobs)).
  Local Notation lookup := (job_binding δ (lookup_job jobs)).
  Local Notation enter := (job_binding δ (enter_job jobs)).
  Local Notation start := (enter_binding (capture_binding release lookup) enter release).
  Local Notation execute := (job_binding δ (block_job jobs)).
  Local Notation exit := (job_binding δ (exit_job jobs)).
  Local Notation test := (job_binding δ (verdict_job jobs)).
  Local Notation restore := (job_binding δ (restore_job jobs)).
  Local Notation leave := (leave_binding release exit test restore).
  Local Notation empty := (λ _ : Id, emp%I).
  Local Notation answer := (api_result Id E).

  Definition suite_post v w (r : answer) :=
    (∃ mid, ⌜body v w r mid⌝ ∗ hold v ∗ locals ∗ transfer hold r ∗ runtime mid (pending r))%I.

  Definition suite_spec x before :=
    (□ ∀ saved v w, ⌜enter_context model x before (Returned (saved,v)) w⌝ -∗
      hold v -∗ locals -∗ runtime w None -∗ run execute v (suite_post v w))%I.

  Definition with_post (action : effect W (completion Id) E) w out :=
    (∃ u, ⌜action w out u⌝ ∗ locals ∗ completion_resources hold out ∗
       runtime u (pending out))%I.

  (* Framing the "as" and return slots independently of leave_spec
     keeps them both alive through arbitrary exit callbacks. The
     final update reconciles those slots with the actual outcome. *)
  Lemma wp_entered_manager x w :
    pair_spec runtime hold (enter_context model) start -∗
    suite_spec x w -∗ leave_spec model runtime hold empty leave -∗ close_locals hold runtime -∗
    hold x -∗ locals -∗ runtime w None -∗
    job_wp δ (manager_program jobs x) (with_post (with_context model body x) w).
  Proof.
    iIntros "#Hstart #Hbody #Hleave #Hclose Hx Hlocals Hw".
    iApply (sequential_finish _ _ _ (λ out, |==> with_post (with_context model body x) w out)%I
      with "[-]"); last by iIntros (out) "H".
    iApply wp_manager.
    iApply (run_wand start with "(Hstart Hx Hw)"). iIntros (setup) "Hs".
    iDestruct "Hs" as (entered Hsetup) "[Hrefs Hw]". destruct setup as [[saved v]|e].
    - iDestruct "Hrefs" as "[Hsaved Hv]".
      iApply (run_wand execute with "(Hbody [//] Hv Hlocals Hw)"). iIntros (r) "Hr".
      iDestruct "Hr" as (mid Hbody) "(Hv & Hlocals & Hreturn & Hw)".
      iPoseProof ("Hleave" $! saved r mid with "Hsaved [] Hw") as "Hend"; first by destruct r.
      iApply (run_wand leave with "Hend"). iIntros (out) "H".
      iDestruct "H" as (u Hleave) "[_ Hw]".
      iMod (close_suite model hold runtime v _ _ _ _ _ Hleave
        with "Hclose Hreturn Hv Hw") as "[Hout Hw]".
      iModIntro. iExists u. iFrame. iPureIntro. by eapply RunBody.
    - iModIntro. iExists entered. iFrame.
      iPureIntro. by apply SetupFailed.
  Qed.

  Variable header : sequential_job State answer.
  Definition acquire_post w out :=
    (∃ u, ⌜acquire w out u⌝ ∗ locals ∗ returned_ref hold out ∗ runtime u (pending out))%I.

  Theorem wp_with_program w :
    pair_spec runtime hold (enter_context model) start -∗
    (∀ x mid, ⌜acquire w (Returned x) mid⌝ -∗ suite_spec x mid) -∗
    leave_spec model runtime hold empty leave -∗ close_locals hold runtime -∗
    job_wp δ header (acquire_post w) -∗
    job_wp δ (chain_job header (manager_program jobs))
      (with_post (chain acquire (with_context model body)) w).
  Proof.
    iIntros "#Hstart Hbody #Hleave #Hclose Hheader".
    iApply wp_chain_job. iApply (sequential_wand with "Hheader").
    iIntros ([x|e]) "H".
    - iDestruct "H" as (mid Hacq) "(Hlocals & Hx & Hw)".
      iPoseProof ("Hbody" $! x mid with "[//]") as "#Hsuite".
      iPoseProof (wp_entered_manager x mid
        with "Hstart Hsuite Hleave Hclose Hx Hlocals Hw") as "Hrun".
      iApply (sequential_wand with "Hrun"). iIntros (out) "H".
      iDestruct "H" as (u Hrun) "H". iExists u. iSplit; last done.
      by iPureIntro; exists (Returned x),mid.
    - iDestruct "H" as (u Hacq) "(Hlocals & _ & Hw)".
      iExists u. iFrame. by iPureIntro; exists (Raised e),u.
  Qed.
End With.
