From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ParseArgs ParseUnits ParseSchedule.
From SnakeEyes.Iris Require Import Contract ParseUnits.

(* A skipped keyword destination stays in the frame. On a late error,
   restore its place before running the ordinary parser's cleanup queue. *)
Section Schedule.
  Context {Σ : gFunctors} {H D Y E : Type}.
  Variable visit : binding Σ (D * H) (unit_result Y E).
  Variable undo : binding Σ D unit.
  Variable report_error : binding Σ problem E.

  Definition settle_entry :
      binding Σ (api_result unit problem * api_result unit E) (api_result unit E).
  Proof.
    refine {| run := λ a Φ,
      match a.2,a.1 with
      | Raised e,_ => Φ (Raised e)
      | Returned _,Raised why => run report_error why (λ e, Φ (Raised e))
      | Returned _,Returned _ => Φ (Returned tt)
      end |}.
    iIntros ([[[]|why] [[]|e]] Φ Ψ) "H Hk"; try by iApply "Hk".
    iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Definition arguments := (list D * list bool * list H * api_result unit problem)%type.

  Definition schedule_entry : binding Σ arguments (answer Y E).
  Proof.
    refine {| run := λ a Φ, let '(((ds,flags),hs),last) := a in
      walk visit (select flags ds) hs (λ ps seen,
        run settle_entry (last,seen) (λ out,
          let all := restore flags Skipped ps in
          match out with
          | Returned _ => Φ (finished all out)
          | Raised _ => rollback undo ds all (Φ (finished all out))
          end)) |}.
    iIntros ([[[ds flags] hs] last] Φ Ψ) "H Hk". iApply (walk_wand with "H").
    iIntros (ps seen) "H". iApply (run_wand with "H").
    iIntros ([[]|e]) "H"; first by iApply "Hk".
    iApply (rollback_wand with "H"). iApply "Hk".
  Defined.

  Context {W O A : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable diagnose : problem -> W -> E -> W -> Prop.

  Definition report_spec :=
    (□ ∀ why w, runtime w None -∗ run report_error why (λ e,
      ∃ after, ⌜diagnose why w e after⌝ ∗ runtime after (Some e)))%I.

  Lemma run_settle last seen w :
    report_spec -∗ runtime w (pending seen) -∗
    run settle_entry (last,seen) (λ out, ∃ after,
      ⌜settle diagnose last seen w out after⌝ ∗ runtime after (pending out)).
  Proof.
    iIntros "#Hreport Hw". destruct seen as [[]|e], last as [[]|why];
      try (iExists w; by iFrame).
    iApply (run_wand with "(Hreport Hw)"). iIntros (e) "H".
    iDestruct "H" as (after Herror) "Hw". iExists after. iFrame. iPureIntro. by exists e.
  Qed.

  Local Notation held := (receipts m runtime slot undo).

  Lemma separate flags us ds :
    length ds = length us -> length flags <= length us ->
    fresh slot us ds -∗ fresh slot (select flags us) (select flags ds) ∗
      (∀ ps, held (select flags us) (select flags ds) ps -∗ held us ds (restore flags Skipped ps)).
  Proof.
    revert us ds. induction flags as [|b flags IH]; intros us ds Hlen Hle.
    - iIntros "$". by iIntros (ps) "$".
    - destruct us as [|a us], ds as [|d ds]; simpl in *; try lia.
      iIntros "[Hd Hds]".
      iDestruct (IH us ds ltac:(lia) ltac:(lia) with "Hds") as "[Hrest Hclose]".
      destruct b.
      + iSplitL "Hd Hrest"; first by iFrame.
        iIntros ([|p ps]) "H"; first done.
        iDestruct "H" as "[$ H]". by iApply "Hclose".
      + iFrame "Hrest". iIntros (ps) "H". iSplitL "Hd".
        { rewrite /receipt /=. by iFrame. }
        by iApply "Hclose".
  Qed.

  Theorem run_schedule permit us ds hs plan w :
    length ds = length us -> length (writes plan) <= length us ->
    schedule_safe m us permit plan w ->
    visit_spec_for m runtime receiver slot visit undo permit -∗ report_spec -∗
    loans receiver hs (inputs (writes plan)) -∗ fresh slot us ds -∗ runtime w None -∗
    run schedule_entry (ds,mask (writes plan),hs,status plan) (λ r,
      loans receiver hs (inputs (writes plan)) ∗
      result_post runtime slot (scheduled m diagnose us plan) us ds w r).
  Proof.
    iIntros (Hlen Hle Hsafe) "#Hvisit #Herror Hloans Hds Hw".
    pose flags := mask (writes plan).
    have Hbound : length flags <= length us by rewrite /flags mask_length.
    iDestruct (separate flags us ds Hlen Hbound with "Hds") as "[Hds Hclose]".
    iPoseProof (run_walk_for m runtime receiver slot visit undo permit
      (select flags us) (select flags ds) hs (inputs (writes plan)) w
      (select_length flags ds us Hlen) (input_bound us _ Hle) Hsafe
      with "Hvisit Hloans Hds Hw") as "H".
    iApply (walk_wand with "H"). iIntros (ps seen) "H".
    iDestruct "H" as (ready Hscan) "(Hloans & Hps & Hw)".
    iPoseProof ("Hclose" with "Hps") as "Hall".
    iPoseProof (run_settle (status plan) seen ready with "Herror Hw") as "H".
    iApply (run_wand with "H"). iIntros ([[]|e]) "H".
    - iDestruct "H" as (after Hlate) "Hw". iFrame "Hloans".
      iExists after. iFrame "Hw". iSplit.
      { iPureIntro. by exists ps,seen,ready,(Returned tt),after. }
      by iApply commit.
    - iDestruct "H" as (failed Hlate) "Hw".
      iPoseProof (run_rollback m runtime slot undo us ds (restore flags Skipped ps) e failed
        with "Hall Hw") as "H".
      iApply (rollback_wand with "H"). iIntros "H".
      iDestruct "H" as (after Hundo) "[Hd Hw]". iFrame "Hloans".
      iExists after. iFrame. iPureIntro. by exists ps,seen,ready,(Raised e),failed.
  Qed.
End Schedule.
