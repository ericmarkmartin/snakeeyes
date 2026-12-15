From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed StringMutation
  BufferExports BufferAccess ByteArrayExports ParseArgs ParseStrings ParseScalars ParseViews
  ParsePinned ParseResize.
From SnakeEyes.CAPI Require Import Ternary Reference AsciiConversion BufferAccess ParsePinned.
From SnakeEyes.Examples.ParseMixed Require Import Code Proof.
Local Open Scope Z_scope.

Section Reentry.
  Context {W O B T K E : Type} `{Countable T, Countable O, !refinedcG Σ}.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Variable changes : mutation_model W O E.
  Variable project : W -> byte_state T O B.
  Variable clear : E -> W -> W -> Prop.
  Hypothesis laws : reflects_arrays changes project.
  Local Notation access := (exports (sources vm)).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation parser := (pinned_api vm sm runtime receiver owned address start auxiliary ticket).
  Local Notation drop := (release_api access runtime address start auxiliary ticket).

  Theorem wp_resize_callback client api release_fn h f p t x y fmt w i op acquired :
    Indexed.contents (arrays (ParseStrings.arguments (sources vm))) TuplePayload w t = Some [x;y] ->
    matches_body [115;42;112] fmt -> route vm TextBuffer x w = Request false ->
    known vm sm changes project clear i op x y w acquired ->
    fntbl_entry client (impl_client_pinned_truth release_fn api) -∗
    parser api -∗ drop release_fn -∗ input h t -∗ name f fmt -∗ view_space p -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ v,
      input h t ∗ name f fmt ∗
      ⌜acquire access x 0 w (Returned i) acquired ∧
        at_index (changed op) (position op) = Some (Some (ParseResize.value op))⌝ ∗
      ∃ mid err failed after,
        ⌜modify changes project i op acquired mid ∧
          StringMutation.fail changes ActiveExport mid err failed⌝ ∗
        match resume op with
        | None =>
            ⌜val_to_Z v i32 = Some (-1) ∧
              BufferAccess.release access i (Some err) failed after⌝ ∗
            view_space p ∗ runtime after (Some err)
        | Some b =>
            ⌜val_to_Z v i32 = Some (truth_int IsTrue b) ∧
              ∃ ready, clear err failed ready ∧ BufferAccess.release access i None ready after⌝ ∗
            cleared_view p ∗ runtime after None
        end }}.
  Proof.
    iIntros (Ht Hfmt Hroute Hknown) "Hfn Hapi Hdrop Hh Hfmt Hp Hw".
    iPoseProof (wp_pinned_truth vm sm runtime receiver owned address start auxiliary ticket
      client api release_fn h f p t x y fmt w Ht Hfmt Hroute
      with "Hfn Hapi Hdrop Hh Hfmt Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after [Hrun Hv]) "[Hw Hp]".
    destruct (blocked vm sm changes project clear i op laws x y w acquired out after Hknown Hrun)
      as [Hg Hobs]. have Hi := proj1 Hobs. iSplit; first done.
    destruct (resume op) as [b|] eqn:Hpolicy.
    - destruct (caught _ _ _ _ _ _ _ _ _ _ Hpolicy Hobs)
        as [-> (mid & e & failed & ready & Hm & He & Hclear & Hd)].
      iExists mid,e,failed,after. iFrame. iPureIntro. split; first done.
      split; first done. by exists ready.
    - destruct (propagated _ _ _ _ _ _ _ _ _ Hpolicy Hobs)
        as (mid & e & failed & Hm & He & -> & Hd).
      iExists mid,e,failed,after. by iFrame.
  Qed.
End Reentry.
