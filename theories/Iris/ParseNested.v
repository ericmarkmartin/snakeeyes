From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseUnits ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseNestedProgram ParseNestedRules ParseNestedWalk.
Require SnakeEyes.Iris.Bind.

Section Nested.
  Context {Σ : gFunctors} {W O A Y E D H F : Type} {max : Z}.
  Variable ops : sequence_ops W O E max.
  Variable m : unit_model W O A Y E.
  Variable step : convert W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable check : binding Σ (nat * H) (status E).
  Variable read : binding Σ (H * nat) (api_result H (fault E)).
  Variable drop : binding Σ H unit.
  Variable visit : binding Σ (D * H) (unit_result Y (fault E)).
  Variable report : binding Σ (list nat * reason) E.
  Variable undo : binding Σ D unit.
  Local Notation units := (translate (@fst A D)).
  Local Notation dests := (translate (@snd A D)).
  Local Notation required := (services ops m step runtime receiver owned slot check read drop visit undo).
  Local Notation body := (group_entry check read drop visit report undo).
  Local Notation entry_type := (binding Σ (H * F * fields D) (answer Y E)).

  Theorem run_nested fs h x w :
    required -∗ report_spec ops runtime report -∗
    receiver h x -∗ fresh slot (leaves (units fs)) (leaves (dests fs)) -∗ runtime w None -∗
    run (body (dests fs)) h (λ r, receiver h x ∗
      result_post runtime slot (parse ops step m (units fs) x)
        (leaves (units fs)) (leaves (dests fs)) w r).
  Proof.
    iIntros "Hservices Hreport Hh Hd Hw".
    iPoseProof (run_group ops m step runtime receiver owned slot check read drop visit undo fs
      with "Hservices") as "Hgroup".
    iApply (run_wand with "(Hgroup Hh Hd Hw)"). iIntros ([ps seen]) "[Hh H]".
    iDestruct "H" as (mid Hgroup) "[Hsteps Hw]".
    iPoseProof (run_settle ops runtime report seen mid with "Hreport Hw") as "H".
    iApply (run_wand with "H"). iIntros ([[]|e]) "H";
      iDestruct "H" as (failed Hsettle) "Hw".
    - iFrame "Hh". iExists failed. iSplit.
      { iPureIntro. by exists ps,seen,mid,(Returned tt),failed. }
      iFrame "Hw". by iApply commit.
    - iPoseProof (run_rollback m runtime slot undo _ _ ps e failed with "Hsteps Hw") as "H".
      iApply (rollback_wand with "H"). iIntros "H".
      iDestruct "H" as (after Hreclaim) "[Hd Hw]".
      iFrame "Hh". iExists after. iFrame. iPureIntro. by exists ps,seen,mid,(Raised e),failed.
  Qed.

  Definition nested_spec (action : fields A -> O -> W -> answer Y E -> W -> Prop)
      (count : nat) (entry : entry_type) :=
    (□ ∀ h f fs x fmt w, ⌜valid m (units fs) fmt ∧ length (leaves (units fs)) = count⌝ -∗
      receiver h x -∗ name f fmt -∗
      fresh slot (leaves (units fs)) (leaves (dests fs)) -∗ runtime w None -∗
      run entry (h,f,dests fs) (λ r, receiver h x ∗ name f fmt ∗
        result_post runtime slot (action (units fs) x)
          (leaves (units fs)) (leaves (dests fs)) w r))%I.

  (* The operation receives a decoded layout of destinations. The direct
     compatibility form has one non-null argument for one outer group. *)
  Definition direct : entry_type :=
    Bind.dispatch (λ a, Bind.invoke (body a.2) a.1.1 Bind.finish).

  Theorem implement_direct count :
    □ required -∗ report_spec ops runtime report -∗
    nested_spec (parse ops step m) count direct.
  Proof.
    iIntros "#Hs #Hr !>" (h f fs x fmt w _) "Hh Hf Hd Hw".
    iPoseProof (run_nested fs h x w with "Hs Hr Hh Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (r) "H". by iFrame.
  Qed.

  Variable start : binding Σ H (api_result H E).

  Definition start_spec :=
    (□ ∀ h t w, receiver h t -∗ runtime w None -∗ run start h (λ input,
      match input with
      | Returned q => ∃ x, ⌜preflight m 1 1 t w (Returned [x]) w⌝ ∗
          receiver q x ∗ (receiver q x -∗ receiver h t) ∗ runtime w None
      | Raised e => ∃ after, ⌜preflight m 1 1 t w (Raised e) after⌝ ∗
          receiver h t ∗ runtime after (Some e)
      end))%I.

  Definition via_tuple : entry_type :=
    Bind.dispatch (λ a, Bind.invoke start a.1.1 (λ input,
      match input with
      | Returned q => Bind.invoke (body a.2) q Bind.finish
      | Raised e => Bind.finish (before_first (length (leaves a.2)) e)
      end)).

  Theorem implement_tuple count :
    start_spec -∗ □ required -∗ report_spec ops runtime report -∗
    nested_spec (tuple ops step m) count via_tuple.
  Proof.
    iIntros "#Hstart #Hs #Hr !>" (h f fs t fmt w _) "Hh Hf Hd Hw".
    iApply (run_wand with "(Hstart Hh Hw)"). iIntros ([q|e]) "H".
    - iDestruct "H" as (x Hpre) "(Hq & Hclose & Hw)".
      iPoseProof (run_nested fs q x w with "Hs Hr Hq Hd Hw") as "H".
      iApply (run_wand with "H"). iIntros (r) "[Hq H]".
      iDestruct "H" as (after Hrun) "[Hd Hw]".
      iFrame "Hf". iSplitL "Hq Hclose"; first by iApply "Hclose".
      iExists after. iFrame. iPureIntro. by exists (Returned [x]),w.
    - iDestruct "H" as (after Hpre) "[Hh Hw]".
      have Hlen : length (leaves (dests fs)) = length (leaves (units fs)) by rewrite !leaf_count.
      cbn [Bind.dispatch Bind.invoke Bind.finish run fst snd]. rewrite Hlen.
      iFrame "Hh Hf". iExists after. iFrame. iPureIntro. by exists (Raised e),after.
  Qed.
End Nested.
