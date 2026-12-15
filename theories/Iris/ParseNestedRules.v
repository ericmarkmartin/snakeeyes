From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseNestedProgram.

Section Rules.
  Context {Σ : gFunctors} {W O A Y E D H : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable step : convert W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable undo : binding Σ D unit.
  Local Notation trace := (receipts m runtime slot undo).

  Definition inspect_spec (check : binding Σ (nat * H) (status E)) :=
    (□ ∀ count h x w, receiver h x -∗ runtime w None -∗ run check (count,h) (λ out,
      receiver h x ∗ ∃ after, ⌜inspect ops count x w out after⌝ ∗ runtime after (indicator out)))%I.

  Definition fetch_spec (read : binding Σ (H * nat) (api_result H (fault E))) :=
    (□ ∀ h i x w, receiver h x -∗ runtime w None -∗ run read (h,i) (λ out,
      receiver h x ∗ ∃ after, runtime after (indicator out) ∗
        match out with
        | Raised f => ⌜fetch ops x i w (Raised f) after⌝
        | Returned q => ∃ y, ⌜fetch ops x i w (Returned y) after⌝ ∗
            receiver q y ∗ (receiver q y -∗ owned q y)
        end))%I.

  Definition drop_spec (drop : binding Σ H unit) :=
    (□ ∀ q y err w, owned q y -∗ runtime w err -∗ run drop q (λ _,
      ∃ after, ⌜release ops y err w after⌝ ∗ runtime after err))%I.

  Definition report_spec (report : binding Σ (list nat * reason) E) :=
    (□ ∀ path why w, runtime w None -∗ run report (path,why) (λ e,
      ∃ after, ⌜diagnose ops path why w e after⌝ ∗ runtime after (Some e)))%I.

  Lemma run_settle report seen w :
    report_spec report -∗ runtime w (indicator seen) -∗
    run (settle_code report) seen (λ out,
      ∃ after, ⌜settle ops seen w out after⌝ ∗ runtime after (pending out)).
  Proof.
    iIntros "#Hreport Hw". destruct seen as [[]|[e|path why]].
    - iExists w. by iFrame.
    - iExists w. by iFrame.
    - iApply (run_wand with "(Hreport Hw)"). iIntros (e) "H".
      iDestruct "H" as (after Hdiag) "Hw". iExists after. iFrame. iPureIntro. by exists e.
  Qed.

  Definition visit_spec (visit : binding Σ (D * H) (unit_result Y (fault E))) :=
    (□ ∀ d h a x w, slot a d Unchanged -∗ receiver h x -∗ runtime w None -∗
      run visit (d,h) (λ r, ∃ after,
        ⌜step a x w r after⌝ ∗ receiver h x ∗ runtime after (indicator (status_of r)) ∗
        receipt m runtime slot undo a d (step_of r)))%I.

  Lemma fresh_parts us tail ds more :
    length us = length ds ->
    fresh slot (us ++ tail) (ds ++ more) -∗ fresh slot us ds ∗ fresh slot tail more.
  Proof.
    revert ds. induction us as [|a us IH]; intros [|d ds] Hlen; try done.
    - iIntros "H". by iFrame.
    - iIntros "[Ha H]". iDestruct (IH ds with "H") as "[Hfirst Hlast]"; first by injection Hlen.
      iFrame "Hlast". by iFrame.
  Qed.

  Lemma combine_receipts us tail ds more ps suffix :
    trace us ds ps -∗ trace tail more suffix -∗ trace (us ++ tail) (ds ++ more) (ps ++ suffix).
  Proof.
    revert ds ps. induction us as [|a us IH]; intros [|d ds] [|p ps]; simpl; iIntros "H Hs"; try done.
    iDestruct "H" as "[Ha H]". iFrame "Ha". by iApply (IH with "H Hs").
  Qed.
End Rules.

Section Existing.
  Context {Σ : gFunctors} {W O A Y E D H : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable undo : binding Σ D unit.

  Lemma immediate_rule raw :
    ParseUnits.visit_spec m runtime receiver slot raw undo -∗
    visit_spec m (immediate m) runtime receiver slot undo (lift_visit raw).
  Proof.
    iIntros "#Hvisit !>" (d h a x w) "Hd Hh Hw".
    iApply (run_wand with "(Hvisit Hd Hh Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hr) "(Hh & Hw & Hd)".
    iExists after. iSplit; first by iPureIntro; exists r.
    destruct r as [[y b]|[written e]]; by iFrame.
  Qed.
End Existing.
