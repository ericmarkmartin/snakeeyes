From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors ExceptionStack.
From SnakeEyes.Iris Require Import Ownership Reference ExceptionStack ContextManager.
From SnakeEyes.Palladium Require Import Language Binding SequentialWP Phases PhaseWP StageJob
  PrimitiveJob ChainJob HandlerAssets ManagerAssets WithWP StatementSlots WithTailRuns
  WithTailWP StatementRaiseWP CatchPattern CatchDecision CatchJobs.

Section Rule.
  Context {W Id : Type} `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable policy : catch_policy W Id.
  Variable active : Id.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable δ : gname.
  Local Notation state := (machine_state W Id).
  Local Notation output := (local_result Id Id Id).

  (* The expression returns an owned target. Validation consumes
     that root on success and failure. The active exception and all
     caller slots stay available, even on an alias. *)
  Definition decision_control :=
    (□ ∀ x w, ⌜match_ready policy active x w⌝ -∗ hold x -∗ runtime w None -∗
       job_wp δ (decision_job policy active x)
         (λ r, ∃ u, ⌜decide_catch policy active x w r u⌝ ∗ runtime u (pending r)))%I.

  Variable fixed : iProp Σ.
  Variable target : list Id -> effect W Id Id.
  Variable evaluate : list Id -> sequential_job state (api_result Id Id).
  Variable choose : bool -> local_effect W Id Id Id.
  Variable arms : bool -> list Id -> sequential_job state output.
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.
  Local Notation test := (test_catch policy active target).
  Local Definition target_post xs w :=
    acquire_post runtime hold (fixed ∗ refs xs) (target xs) w.

  Lemma wp_check xs w :
    (∀ x u, target xs w (Returned x) u -> match_ready policy active x u) ->
    decision_control -∗ job_wp δ (evaluate xs) (target_post xs w) -∗
    job_wp δ (check_job policy active evaluate xs) (λ r,
      ∃ u, ⌜test xs w r u⌝ ∗ fixed ∗ refs xs ∗ runtime u (pending r)).
  Proof.
    iIntros (Hready) "#Hmatch H". iApply wp_chain_job.
    iApply (sequential_wand with "H"). iIntros ([x|e]) "H".
    - iDestruct "H" as (u Htarget) "((Hf & Hxs) & Hx & Hu)".
      iPoseProof ("Hmatch" $! x u with "[] Hx Hu") as "H"; first by iPureIntro; apply Hready.
      iApply (sequential_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (t Htest) "Ht". iExists t. iFrame.
      iPureIntro. by exists (Returned x),u.
    - iDestruct "H" as (u Htarget) "((Hf & Hxs) & _ & Hu)". iExists u. iFrame.
      iPureIntro. by exists (Raised e),u.
  Qed.

  (* A failing test selects neither branch. Only the actually
     chosen continuation needs to support the post-test world. *)
  Lemma wp_select_catch xs w :
    (∀ x u, target xs w (Returned x) u -> match_ready policy active x u) ->
    decision_control -∗ job_wp δ (evaluate xs) (target_post xs w) -∗
    (∀ b u, ⌜test xs w (Returned b) u⌝ -∗
      statement_spec runtime hold fixed δ (choose b) (arms b) xs u) -∗
    job_wp δ (select_job policy active evaluate arms xs)
      (statement_post runtime hold fixed (select_catch policy active target choose) xs w).
  Proof.
    iIntros (Hready) "#Hmatch Heval Hchoose". iApply wp_stage_job.
    iPoseProof (wp_check xs w Hready with "Hmatch Heval") as "H".
    iApply (sequential_wand with "H"). iIntros ([b|e]) "H".
    - iDestruct "H" as (u Htest) "(Hf & Hxs & Hu)".
      iPoseProof ("Hchoose" $! b u with "[//] Hf Hxs Hu") as "H".
      iApply (sequential_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (t Hrun) "(Hf & Hys & Hr & Ht)".
      iExists t. iFrame. iPureIntro. by exists (Returned b),u.
    - iDestruct "H" as (u Htest) "(Hf & Hxs & Hu)". iExists u. iFrame.
      iPureIntro. by exists (Raised e),u.
  Qed.
End Rule.

Section Graph.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable policy : catch_policy W Id.
  Variable active : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable s : handler_stack Id.

  Theorem managed_decision :
    (□ ∀ target, inactive_control γ heap extra (invalid_target policy active target)) -∗
    decision_control policy active (managed_runtime γ η δ heap extra s) (root γ) δ.
  Proof.
    iIntros "#Hinvalid !>" (x w Hready) "Hx [(Ht & Hg & Hextra) Hs]".
    apply decision_progress in Hready as (r & t & Hex).
    iApply (wp_primitive (check_target policy active x) δ (w,None) with "Ht").
    { by exists r,(t,pending r). }
    iIntros (out [u err] (_ & Hd & Herr)) "Ht".
    change (err = pending out) in Herr. subst err. iExists u.
    change (decide_catch policy active x w out u) in Hd.
    iAssert (⌜decide_catch policy active x w out u⌝)%I as "$".
    { done. }
    destruct out as [b|e].
    - apply match_accepted in Hd as [-> _].
      iMod (graph_release with "Hg Hx") as "Hg". by iModIntro; iFrame.
    - apply match_invalid in Hd as (_ & _ & Hbad).
      iPoseProof ("Hinvalid" $! x) as "#Hbad".
      iMod ("Hbad" with "[//] Hg Hextra") as "[Hg Hextra]".
      iMod (graph_release with "Hg Hx") as "Hg". by iModIntro; iFrame.
  Qed.
End Graph.
