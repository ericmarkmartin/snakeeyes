From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From SnakeEyes.Runtime Require Import Result Effects SequenceStorage BuilderProfile
  BuildValue BuildFormat ObjectBuild ParseArgs ArgumentChoice BuildParse.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles BuildParse.
From SnakeEyes.CAPI Require Import Binary Ternary Binding WithTemporary CString
  AsciiConversion ParseArgs HandleTable HandleDrop RootPointer PositionLink TestedBuild.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof Linked.

Section Roundtrip.
  Context `{Countable Id, !Infinite Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (sequence_entry Id), !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Variable tab : table Id.
  Local Notation ptr := (address tab).
  Local Notation state := (shared policy γ η ρ empty none system typ).
  Local Notation build := (prediction policy empty none).
  Local Notation writer := (tests policy γ η ρ empty none tab 1%nat).
  Local Notation reader := (formats γ ρ system typ tab supplied direct TupleInput 1%nat).

  Lemma encodes_pointer (r : api_result Id Id) v :
    val_to_loc v = Some (outcome_pointer tab r) -> ∃ p, pointer_value v p.
  Proof.
    destruct r as [x|e]; intros Hv; last by exists None.
    exists (Some (ptr x)). split; [done|apply nonnull].
  Qed.

  Theorem wp_build_and_hold how mode client make load parse pin drop (f g : loc * Qp) s u x w :
    accepts how [mode] s -> matches (shape false) u ->
    let after := (build how [(mode,x)] w).2 in
    let out := outcome policy empty none system typ false how [(mode,x)] w in
    fntbl_entry client (impl_client_build_and_hold drop load make) -∗
    fntbl_entry load (impl_client_hold pin parse) -∗
    writer make -∗ reader parse -∗ promotes γ tab pin -∗ drops γ tab drop -∗
    name f s -∗ name g u -∗ root γ x -∗ state w None -∗
    WP call_three client f.1 (ptr x) g.1 {{ v,
      name f s ∗ name g u ∗ remaining γ mode x ∗
      ⌜val_to_loc v = Some (outcome_pointer tab out)⌝ ∗
      success_refs (testable γ tab) out ∗ state after (pending out) }}.
  Proof.
    iIntros (Hs Hu after out) "Hfn Hload Hmake Hparse Hpin #Hdrop Hf Hg Hx Hw".
    iApply (wp_build_temporary with "Hfn").
    iPoseProof (TestedBuild.wp_one policy γ η ρ empty none system typ tab how mode make x w f s
      Hs with "Hmake Hf Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Hcheck & %Hv & Hf & Hkeep & Href & Hw)".
    unfold out, after, outcome.
    destruct (build how [(mode,x)] w) as [[t|e] mid]; last first.
    { iLeft. iSplit; first done. iIntros (z Hz). by iFrame. }
    iRight. iExists (ptr t).
    have Ht : pointer_value v (Some (ptr t)) by split; [done|apply nonnull].
    iSplit; first done. iSplitL "Hcheck"; first by iApply "Hcheck".
    iEval (rewrite parser_view) in "Hw". iDestruct "Hw" as "[Hw Hrest]".
    iPoseProof (wp_load γ ρ system typ tab false load parse pin t g u (sequence_heap mid)
      Hu with "Hload Hparse Hpin Href Hg Hw") as "H".
    iApply (wp_wand with "H"). iIntros (r) "(Ht & Hg & %Hr & Hr & Hw)".
    iSplit; first by iPureIntro; eapply encodes_pointer.
    set reply := answer system typ false t (sequence_heap mid).
    iAssert (state mid (pending reply)) with "[Hw Hrest]" as "Hw".
    { rewrite parser_view. by iFrame. }
    iPoseProof (release_temporary policy γ η ρ empty none system typ t mid (pending reply)
      with "Ht Hw") as "H".
    iPoseProof ("Hdrop" $! v (Some t) (λ _, state mid (pending reply)) with "[//] H") as "H".
    iApply (wp_wand with "H"). iIntros (_) "Hw". by iFrame.
  Qed.
End Roundtrip.
