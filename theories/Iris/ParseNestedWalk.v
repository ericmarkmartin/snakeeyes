From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ParseUnits ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseNestedProgram ParseNestedRules.
Require SnakeEyes.Iris.Bind.

Section Traversal.
  Context {Σ : gFunctors} {W O A Y E D H : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable step : convert W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable check : binding Σ (nat * H) (status E).
  Variable read : binding Σ (H * nat) (api_result H (fault E)).
  Variable drop : binding Σ H unit.
  Variable visit : binding Σ (D * H) (unit_result Y (fault E)).
  Variable undo : binding Σ D unit.
  Local Notation trace := (receipts m runtime slot undo).
  Local Notation result := (progress_result Y E).

  Definition one_rule (part : action W O Y E) us ds (code : binding Σ H result) :=
    (□ ∀ h x w, receiver h x -∗ fresh slot us ds -∗ runtime w None -∗ run code h (λ r,
      receiver h x ∗ ∃ after, ⌜part x w r.1 r.2 after⌝ ∗ trace us ds r.1 ∗
        runtime after (indicator r.2)))%I.

  Definition many_rule (part : traversal W O Y E) us ds (code : binding Σ (H * nat) result) :=
    (□ ∀ h i x w, receiver h x -∗ fresh slot us ds -∗ runtime w None -∗ run code (h,i) (λ r,
      receiver h x ∗ ∃ after, ⌜part x i w r.1 r.2 after⌝ ∗ trace us ds r.1 ∗
        runtime after (indicator r.2)))%I.

  Lemma run_leaf a d :
    visit_spec m step runtime receiver slot undo visit -∗
    one_rule (leaf step a) [a] [d] (leaf_code visit d).
  Proof.
    iIntros "#Hvisit !>" (h x w) "Hh [Hd _] Hw".
    iApply (run_wand with "(Hvisit Hd Hh Hw)"). iIntros (r) "H".
    iDestruct "H" as (after Hstep) "(Hh & Hw & Hd)".
    iFrame "Hh". iExists after. iSplit; first by iPureIntro; exists r. by iFrame.
  Qed.

  Lemma run_gate count us ds part code :
    length ds = length us ->
    inspect_spec ops runtime receiver check -∗ many_rule part us ds code -∗
    one_rule (gate ops count (length us) part) us ds (gate_code check count (length ds) code).
  Proof.
    iIntros (Hlen) "#Hcheck #Hread !>". iIntros (h x w) "Hh Hd Hw".
    iApply (run_wand with "(Hcheck Hh Hw)"). iIntros ([[]|f]) "[Hh H]";
      iDestruct "H" as (ready Hcheck) "Hw".
    - iApply (run_wand with "(Hread Hh Hd Hw)"). iIntros (r) "[Hh H]".
      iDestruct "H" as (after Hread) "[Hd Hw]".
      iFrame "Hh". iExists after. iFrame. iPureIntro. by exists (Returned tt),ready.
    - iFrame "Hh". iExists ready. iFrame "Hw". rewrite Hlen.
      iSplit; first by iPureIntro; exists (Raised f),ready. by iApply skipped.
  Qed.

  Lemma run_more us ds tail rest first later head code :
    length ds = length us -> length rest = length tail ->
    fetch_spec ops runtime receiver owned read -∗ drop_spec ops runtime owned drop -∗
    one_rule first us ds head -∗ many_rule later tail rest code -∗
    many_rule (more ops (length us) (length tail) first later) (us ++ tail) (ds ++ rest)
      (more_code read drop (length ds) (length rest) head code).
  Proof.
    iIntros (Hlen Hrest) "#Hread #Hdrop #Hone #Hmany !>". iIntros (h i x w) "Hh Hd Hw".
    iApply (run_wand with "(Hread Hh Hw)"). iIntros ([q|f]) "[Hh H]";
      iDestruct "H" as (ready) "[Hw H]".
    - iDestruct "H" as (y Hy) "[Hy Hclose]".
      iDestruct (fresh_parts slot us tail ds rest (eq_sym Hlen) with "Hd") as "[Ha Hds]".
      iApply (run_wand with "(Hone Hy Ha Hw)"). iIntros ([prefix seen]) "[Hy H]".
      iDestruct "H" as (mid Hfirst) "[Ha Hw]". iPoseProof ("Hclose" with "Hy") as "Hy".
      iApply (run_wand with "(Hdrop Hy Hw)"). iIntros (_) "H".
      iDestruct "H" as (released Hrel) "Hw". cbn [fst snd] in Hfirst,Hrel.
      destruct seen as [[]|issue].
      + iApply (run_wand with "(Hmany Hh Hds Hw)"). iIntros ([suffix out]) "[Hh H]".
        iDestruct "H" as (after Hsuffix) "[Hds Hw]".
        iFrame "Hh". iExists after. iFrame "Hw". iSplit.
        { iPureIntro. exists (Returned y),ready. split; first done.
          exists prefix,(Returned tt),mid,released. split; first done. split; first done.
          by exists suffix. }
        by iApply (combine_receipts with "Ha Hds").
      + iFrame "Hh". iExists released. rewrite Hrest.
        iSplit.
        { iPureIntro. exists (Returned y),ready. split; first done.
          by exists prefix,(Raised issue),mid,released. }
        iPoseProof (skipped m runtime slot undo tail rest with "Hds") as "Hds".
        iSplitL "Ha Hds"; first by iApply (combine_receipts with "Ha Hds").
        by destruct issue.
    - iDestruct "H" as %Herror. iFrame "Hh". iExists ready. iFrame "Hw".
      rewrite Hlen Hrest. iSplit; first by iPureIntro; exists (Raised f),ready.
      rewrite -length_app. by iApply skipped.
  Qed.
  Definition services :=
    (inspect_spec ops runtime receiver check ∗
     fetch_spec ops runtime receiver owned read ∗
     drop_spec ops runtime owned drop ∗
     visit_spec m step runtime receiver slot undo visit)%I.

  Local Notation units := (translate (@fst A D)).
  Local Notation dests := (translate (@snd A D)).

  Lemma run_walk fs :
    services -∗ many_rule (ParseNested.walk ops step (units fs))
      (leaves (units fs)) (leaves (dests fs))
      (walk_code check read drop visit (dests fs)).
  Proof.
    iIntros "(#Hcheck & #Hread & #Hdrop & #Hvisit)".
    induction fs as [|[a d] rest IH|inside IH rest HR].
    - iIntros "!>" (h i x w) "Hh _ Hw". iFrame "Hh". iExists w. by iFrame.
    - cbn [translate leaves fst snd ParseNested.walk walk_code].
      iApply (run_more [a] [d] (leaves (units rest)) (leaves (dests rest))
        with "Hread Hdrop [] []"); [done|by rewrite !leaf_count| |exact IH].
      by iApply (run_leaf with "Hvisit").
    - cbn [translate leaves ParseNested.walk walk_code].
      iApply (run_more with "Hread Hdrop [] []"); [by rewrite !leaf_count|by rewrite !leaf_count| |exact HR].
      rewrite !translate_members. iApply (run_gate with "Hcheck []"); [by rewrite !leaf_count|exact IH].
  Qed.

  Theorem run_group fs :
    services -∗ one_rule (group ops step (units fs))
      (leaves (units fs)) (leaves (dests fs))
      (group_code check read drop visit (dests fs)).
  Proof.
    iIntros "(#Hcheck & #Hread & #Hdrop & #Hvisit)".
    rewrite /group /group_code !translate_members.
    iApply (run_gate with "Hcheck []"); first by rewrite !leaf_count.
    iApply run_walk. by iFrame "#".
  Qed.
End Traversal.
