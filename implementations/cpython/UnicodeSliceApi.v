From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Reference Unary Text ObjectCall Slices.
From SnakeEyes.CPython Require Import UnicodeJoinSource UnicodeJoinText UnicodeSliceFrame
  UnicodeSliceBounds UnicodeSliceBranches UnicodeSubstring UnicodeSliceRoute
  UnicodeSliceSpan UnicodeSliceSource UnicodeSliceLoan UnicodeSliceRanges.
Require SnakeEyes.CPython.ContainerCode.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition ul_errors e :=
    (□ ∀ w, runtime w None -∗ WP ul_index_error e {{ _,
      ∃ err after, ⌜fail_text model StringIndex w err after⌝ ∗ runtime after (Some err) }})%I.

  Definition ul_empty_result e :=
    (□ ∀ w, runtime w None -∗ WP Call (Val (ul_empty e)) []
      {{ object_post runtime owned (build model [] w) }})%I.

  (* The original row is restored before a whole-string operation
     or an error setter. A proper slice lends only the selected bytes
     while the constructor runs, then closes the loan in its new world. *)
  Theorem wp_substring_ranges e api links :
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    ul_ranges model runtime receiver owned e links -∗
    from_object_spec model runtime receiver owned (ul_same e) -∗
    ul_errors e -∗ ul_empty_result e -∗
    substring_spec model runtime receiver owned api.
  Proof.
    iIntros "#Hfn #Hlen #Hrows #Hwhole #Hbad #Hempty !>" (p iv jv x s i j w Hi Hj)
      "[Hp %Hview] Hw".
    rewrite -object_resources_equiv (ul_action model x s i j). cbn zeta.
    iDestruct ("Hrows" $! p x s i j w with "[] Hp Hw") as (input inner (Htext & Hsize & Ha))
      "(Hentries & Hsource & Hw & Hclose & Hbuilder)"; first done.
    have [Hn _] := Htext.
    have Heq : ui_length input = character_count s by rewrite /ui_length Hn.
    iPoseProof (uj_source_length _ p input with "Hlen") as "#Hread".
    iEval (rewrite Heq) in "Hread".
    iApply (wp_PyUnicode_Substring _ _ _ _ _ _ _ _ _ _ Hi Hj with "Hfn Hread Hsource").
    iIntros "Hsource". rewrite /ul_route.
    destruct (ul_whole i (Z.min j (character_count s)) (character_count s)) eqn:Hsame.
    { iDestruct ("Hclose" with "Hsource Hw") as "[Hp Hw]".
      iPoseProof ("Hwhole" $! p x s w with "[$Hp] Hw") as "Hcall"; first done.
      by iEval (rewrite -object_resources_equiv) in "Hcall". }
    rewrite /ul_partial. destruct (ul_negative i (Z.min j (character_count s))) eqn:Hneg.
    { iDestruct ("Hclose" with "Hsource Hw") as "[Hp Hw]".
      iApply (wp_wand with "(Hbad Hw)"). iIntros (v) "(%err & %after & %Hstep & Hw)".
      iFrame "Hp". iExists (Raised err), after. iSplit; first by iPureIntro; exists err.
      iFrame. iPureIntro. apply val_to_of_loc. }
    rewrite /ul_range. destruct (ul_outside i (Z.min j (character_count s)) (character_count s)) eqn:Hout.
    { iDestruct ("Hclose" with "Hsource Hw") as "[Hp Hw]".
      iApply (wp_wand with "(Hempty Hw)"). by iIntros (v) "$". }
    have [Hlo Hhi] := ul_inside _ _ _ Hneg Hout.
    iApply (ul_load _ _ _ _ _ _ _ _ Htext Hsize Hlo Hhi with "Hentries Hsource").
    iIntros "[Hspan Hback]".
    iSpecialize ("Hbuilder" with "[] Hspan Hw").
    { iPureIntro. exact (conj Hlo (conj Hhi Hsame)). }
    iApply (ul_consume_mono with "Hbuilder"). iIntros (v) "[Hspan Hpost]".
    by iApply (ul_return with "Hclose (Hback Hspan) Hpost").
  Qed.

  Theorem wp_substring_api e api links :
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    ul_rows model runtime receiver owned e links -∗
    from_object_spec model runtime receiver owned (ul_same e) -∗
    ul_errors e -∗ ul_empty_result e -∗
    substring_spec model runtime receiver owned api.
  Proof.
    iIntros "Hfn Hlen Hrows Hwhole Hbad Hempty".
    iPoseProof (ul_ranges_of_rows with "Hrows") as "Hranges".
    by iApply (wp_substring_ranges with "Hfn Hlen Hranges Hwhole Hbad Hempty").
  Qed.
End API.
