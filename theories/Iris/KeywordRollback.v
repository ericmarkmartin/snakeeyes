From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits KeywordCode KeywordScan.
From SnakeEyes.Iris Require Import Contract ParseUnits KeywordMachine.

Module K := SnakeEyes.Runtime.KeywordScan.

Section Services.
  Context {Σ : gFunctors} {W O A Y E H D : Type}.
  Variable m : unit_model W O A Y E.
  Variable c : control W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable held : W -> option E -> H -> O -> iProp Σ.
  Variable eligible : O -> Prop.
  Variable permit : A -> O -> W -> Prop.
  Variable svc : services Σ O H D Y E.

  Local Notation tickets := (receipts m runtime slot (undo svc)).
  Local Notation action :=
    (list A -> W -> list (progress Y) -> api_result unit E -> W -> Prop).

  (* Keep the converted prefix in reverse order while scanning forward.
     Each callback borrows the prefix and suffix. It can inspect them, but
     must return both, including all outstanding cleanup obligations. *)
  Record history := History {
    units : list A;
    cells : list D;
    trace : list (progress Y)
  }.
  Definition push a d step past :=
    History (a::units past) (d::cells past) (step::trace past).
  Definition saved past := tickets (units past) (cells past) (trace past).

  Definition can_pin :=
    (□ ∀ x w, ⌜eligible x⌝ -∗ runtime w None -∗
       run (pin svc) x (λ h, held w None h x))%I.

  Definition probed key w (actual : api_result (option H) E) :=
    match actual with
    | Returned (Some h) => (∃ x mid, ⌜get c key w (Returned (Some x)) mid⌝ ∗
        held mid None h x)%I
    | Returned None => (∃ mid, ⌜get c key w (Returned None) mid⌝ ∗ runtime mid None)%I
    | Raised e => (∃ mid, ⌜get c key w (Raised e) mid⌝ ∗ runtime mid (Some e))%I
    end.

  Definition can_probe :=
    (□ ∀ key w past us ds, runtime w None -∗ saved past -∗ fresh slot us ds -∗
      run (probe svc) key (λ actual, probed key w actual ∗ saved past ∗ fresh slot us ds))%I.

  Definition can_visit :=
    (□ ∀ d h a x w past us ds, ⌜permit a x w⌝ -∗
       held w None h x -∗ slot a d Unchanged -∗ saved past -∗ fresh slot us ds -∗
       run (visit svc) (d,h) (λ reply, ∃ mid, ⌜advance m a x w reply mid⌝ ∗
         held mid (unit_error reply) h x ∗ saved (push a d (step_of reply) past) ∗
         fresh slot us ds))%I.

  Definition can_release :=
    (□ ∀ h x w err past us ds, held w err h x -∗ saved past -∗ fresh slot us ds -∗
       run (release svc) h (λ _, ∃ mid, ⌜K.release c x err w mid⌝ ∗ runtime mid err ∗
         saved past ∗ fresh slot us ds))%I.

  Definition can_signal :=
    (□ ∀ why w past us ds, runtime w None -∗ saved past -∗ fresh slot us ds -∗
       run (signal svc) why (λ e, ∃ after, ⌜diagnose c why w e after⌝ ∗
         runtime after (Some e) ∗ saved past ∗ fresh slot us ds))%I.

  Definition supports :=
    (can_pin ∗ can_probe ∗ can_visit ∗ can_release ∗ can_signal)%I.

  Definition post (step : action) us ds w (r : transcript Y E) :=
    (∃ after, ⌜step us w r.1 r.2 after⌝ ∗
       runtime after (pending r.2) ∗ tickets us ds r.1)%I.

  Definition satisfies task :=
    (∀ past us ds w, ⌜length ds = length us⌝ -∗ ⌜space task <= length us⌝ -∗
       ⌜safe m c permit task us w⌝ -∗ runtime w None -∗ saved past -∗ fresh slot us ds -∗
       run (interpret svc task) ds (λ r, saved past ∗ post (scan m c task) us ds w r))%I.

  Lemma run_temporary (keep : bool) x h task past us ds w :
    length ds = length us ->
    (if keep then S (space task) else space task) <= length us ->
    safe_temporary m c permit keep x (safe m c permit task) us w ->
    can_visit -∗ can_release -∗ satisfies task -∗
    held w None h x -∗ saved past -∗ fresh slot us ds -∗
    run (temporary svc keep h (interpret svc task)) ds (λ r,
      saved past ∗ post (K.temporary m c keep x (scan m c task)) us ds w r).
  Proof.
    iIntros (Hlen Hspace Hsafe) "#Hv #Hr Hnext Hx Hb Hds".
    destruct keep; last first.
    - iApply (run_wand with "(Hr Hx Hb Hds)"). iIntros (_) "H".
      iDestruct "H" as (mid Hd) "(Hw & Hb & Hds)".
      iApply (run_wand with "(Hnext [] [] [] Hw Hb Hds)"); [done|done|by iPureIntro; apply Hsafe|].
      iIntros (r) "[$ H]". iDestruct "H" as (after Hrun) "[Hw Hd]".
      iExists after. iFrame. iPureIntro. by exists mid.
    - destruct us as [|a us],ds as [|d ds]; simpl in Hlen,Hspace; try lia.
      destruct Hsafe as [Hp Hsafe]. iDestruct "Hds" as "[Hd Hds]".
      iApply (run_wand with "(Hv [] Hx Hd Hb Hds)"); first done.
      iIntros (reply) "H". iDestruct "H" as (mid Hv) "(Hx & Hb & Hds)".
      iApply (run_wand with "(Hr Hx Hb Hds)"). iIntros (_) "H".
      iDestruct "H" as (last Hr) "(Hw & Hb & Hds)".
      destruct reply as [[y b]|[written e]].
      + iApply (run_wand with "(Hnext [] [] [] Hw Hb Hds)");
          [iPureIntro; lia|iPureIntro; lia|by iPureIntro; eapply Hsafe|].
        iIntros ([steps out]) "[[Hd Hb] H]". iFrame "Hb".
        iDestruct "H" as (after Hrun) "[Hw Hds]". iExists after.
        rewrite /prefix /=. iFrame. iPureIntro.
        exists (Returned (y,b)),mid,last. split; first done. split; first done. by exists steps.
      + iDestruct "Hb" as "[Hd $]". iExists last.
        rewrite /prefix /quiet /= (Nat.succ_inj _ _ Hlen). iFrame.
        iSplit; last by iApply skipped.
        iPureIntro. by exists (Raised (written,e)),mid,last.
  Qed.

  Lemma run_interpret task :
    admissible eligible task -> supports -∗ satisfies task.
  Proof.
    induction task as [|why|x task IH|task IH|key keep miss Hmiss hit Hhit];
      intros Ha; iIntros "#Hs"; iIntros (past us ds w Hlen Hspace Hsafe) "Hw Hb Hds";
      iDestruct "Hs" as "(#Hpin & #Hprobe & #Hv & #Hr & #Hsignal)".
    - iFrame "Hb". iExists w. rewrite /quiet Hlen /=. iFrame. iSplit; first done. by iApply skipped.
    - iApply (run_wand with "(Hsignal Hw Hb Hds)"). iIntros (e) "H".
      iDestruct "H" as (after He) "(Hw & $ & Hds)". iExists after.
      rewrite /quiet Hlen /=. iFrame. iSplit; last by iApply skipped.
      iPureIntro. by exists e.
    - destruct Ha as [Hx Ha]. iApply (run_wand with "(Hpin [] Hw)"); first done.
      iIntros (h) "Hx". iApply (run_temporary true x h task past us ds w
        Hlen Hspace Hsafe with "Hv Hr [] Hx Hb Hds").
      iApply IH; first done. by repeat iSplit.
    - destruct us as [|a us], ds as [|d ds]; simpl in Hlen,Hspace; try lia.
      iDestruct "Hds" as "[Hd Hds]".
      iPoseProof (IH Ha with "[]") as "Hk"; first by repeat iSplit.
      iSpecialize ("Hk" $! (push a d Skipped past) us ds w).
      iApply (run_wand with "(Hk [] [] [] Hw [Hd Hb] Hds)");
        [iPureIntro; lia|iPureIntro; lia|done|rewrite /saved /push /= /receipt /=; by iFrame|].
      iIntros ([steps out]) "[[Hd $] H]".
      iDestruct "H" as (after Hrun) "[Hw Hds]". iExists after.
      rewrite /prefix /=. iFrame. iPureIntro. by exists steps.
    - destruct Ha as [Ha Hb]. simpl in Hspace.
      iApply (run_wand with "(Hprobe Hw Hb Hds)"). iIntros ([[h|]|e]) "(H & Hb & Hds)".
      + iDestruct "H" as (x mid Hg) "Hx".
        iPoseProof (run_temporary keep x h hit past us ds mid Hlen
          (Nat.le_trans _ _ _ (Nat.le_max_r _ _) Hspace)
          (Hsafe (Some x) mid Hg) with "Hv Hr [] Hx Hb Hds") as "H".
        { iApply Hhit; first done. by repeat iSplit. }
        iApply (run_wand with "H"). iIntros (r) "[$ H]".
        iDestruct "H" as (after Hrun) "[Hw Hds]".
        iExists after. iFrame. iPureIntro. by exists (Returned (Some x)),mid.
      + iDestruct "H" as (mid Hg) "Hw".
        iPoseProof (Hmiss Ha with "[]") as "Hk"; first by repeat iSplit.
        iApply (run_wand with "(Hk [] [] [] Hw Hb Hds)");
          [done|iPureIntro; lia|by iPureIntro; exact (Hsafe None mid Hg)|].
        iIntros (r) "[$ H]". iDestruct "H" as (after Hrun) "[Hw Hds]".
        iExists after. iFrame. iPureIntro. by exists (Returned None),mid.
      + iDestruct "H" as (mid Hg) "Hw". iFrame "Hb". iExists mid.
        rewrite /quiet Hlen /=. iFrame. iSplit; last by iApply skipped.
        iPureIntro. by exists (Raised e),mid.
  Qed.

  Theorem run_execute task us ds w :
    admissible eligible task -> length ds = length us -> space task <= length us ->
    safe m c permit task us w ->
    supports -∗ fresh slot us ds -∗ runtime w None -∗
    run (execute svc task) ds (result_post runtime slot (parse m c task us) us ds w).
  Proof.
    iIntros (Ha Hlen Hspace Hsafe) "Hs Hd Hw".
    iPoseProof (run_interpret task Ha with "Hs") as "H".
    iSpecialize ("H" $! (History [] [] []) us ds w).
    iApply (run_wand with "(H [] [] [] Hw [] Hd)"); try done.
    iIntros ([steps [[]|e]]) "[_ H]"; iDestruct "H" as (mid Hscan) "[Hw Hsteps]".
    - iExists mid. iSplit.
      { iPureIntro. exists steps, (Returned tt), mid. done. }
      iFrame "Hw". by iApply commit.
    - iPoseProof (run_rollback m runtime slot (undo svc) us ds steps e mid with "Hsteps Hw") as "H".
      iApply (rollback_wand with "H"). iIntros "H".
      iDestruct "H" as (after Hrec) "[Hslots Hw]".
      iExists after. iFrame. iPureIntro. by exists steps, (Raised e), mid.
  Qed.
End Services.

(* An ordinary converter with an independent loan suffices when no
   callback needs to inspect other outputs. *)
Section Framed.
  Context {Σ : gFunctors} {W O A Y E H D : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable svc : services Σ O H D Y E.

  Definition owned w err h x := (receiver h x ∗ runtime w err)%I.

  Lemma framed_visit permit :
    visit_spec_for m runtime receiver slot (visit svc) (undo svc) permit -∗
    can_visit m runtime slot owned permit svc.
  Proof.
    iIntros "#Hv !>". iIntros (d h a x w past us ds Hpermit) "[Hh Hw] Hd Hb Hds".
    iApply (run_wand with "(Hv [] Hd Hh Hw)"); first done.
    iIntros (reply) "H". iDestruct "H" as (mid Hrun) "(Hh & Hw & Hd)".
    iExists mid. rewrite /owned. iFrame. destruct reply as [[y b]|[written e]]; by iFrame.
  Qed.
End Framed.
