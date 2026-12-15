From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed BufferExports BufferAccess
  ParseArgs ParseUnits ParseChoice ParseScalars ParseStrings ParseViews ParsePinned.
From SnakeEyes.Iris Require Import Contract BufferAccess ParseUnits ParseChoice.
From SnakeEyes.CAPI Require Import Reference AsciiConversion BufferAccess ParseArgs ParseUnits
  ParseProfile ParseChoice.
Require SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseViews.

Definition abi := combine views scalars.
Definition signature := [inl ParseViews.Descriptor;inr ParseScalars.IntOut].

Section Pinned.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable address : O -> loc.
  Variable start : B -> loc.
  Variable auxiliary : loc -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation access := (exports (sources vm)).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation model := (choice (buffers vm) (Runtime.ParseScalars.scalars sm)).

  Definition slot := mixed_slot (ParseViews.slot owned address start auxiliary ticket)
    ParseScalars.scalar_slot.
  Definition pinned_api := mixed_api abi model runtime receiver slot signature.

  Definition call_post h f p n t x y fmt w (v : val) :=
    (input h t ∗ name f fmt ∗
      ((⌜val_to_Z v i32 = Some 0⌝ ∗ n ↦|it_layout i32| ∗ view_space p ∗
         ∃ e after, ⌜pinned vm sm x y w (Raised e) after⌝ ∗ runtime after (Some e)) ∨
       (⌜val_to_Z v i32 = Some 1⌝ ∗
         ∃ i acquired b ready, ⌜acquire access x 0 w (Returned i) acquired ∧
           truth sm y acquired (Returned b) ready⌝ ∗
           active (view_fields address start auxiliary) ticket p i ∗
           ParseScalars.stored i32 n (truth_int IsTrue b) ∗ runtime ready None)))%I.

  Lemma wp_test api h f p n t x y fmt w :
    Indexed.contents (arrays (arguments (sources vm))) TuplePayload w t = Some [x;y] ->
    matches_body [115;42;112] fmt ->
    route vm TextBuffer x w = Request false ->
    pinned_api api -∗ input h t -∗ name f fmt -∗ view_space p -∗ n ↦|it_layout i32| -∗
    runtime w None -∗
    WP Call (Val api) [Val h;Val f.1;Val p;Val n] {{ call_post h f p n t x y fmt w }}.
  Proof.
    iIntros (Ht Hfmt Hr) "Hapi Ht Hfmt Hp Hn Hw".
    iDestruct "Hn" as (old Hval Hn) "Hn".
    iPoseProof (wp_two (spread abi) (shape abi signature) model runtime input slot
      api h f (inl (TextBuffer,p)) (inr (Predicate,n,old)) t
      (inl TextBuffer) (inr Predicate) x y fmt w Ht Hfmt eq_refl
      with "Hapi Ht Hfmt [Hp] [Hn] Hw") as "H"; [by iFrame|by iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hd Hw]".
    apply (parsed vm sm _ _ _ _ _ Hr) in Hrun.
    inversion Hrun as [e failed Hget|i acquired e failed last Hget Htruth Hdrop|
      i acquired b ready Hget Htruth]; subst;
      iDestruct "Hd" as "([_ Hp] & [_ Hn] & _)".
    - iLeft. iFrame "Hp". iSplit; first done. iSplitL "Hn".
      { iDestruct "Hn" as "[_ Hn]". iExists old. by iFrame. }
      iExists e,after. iFrame. iPureIntro. apply pinned_failure. by left.
    - iLeft. iDestruct (reuse_view with "Hp") as "Hp". iFrame "Hp".
      iSplit; first done. iSplitL "Hn".
      { iDestruct "Hn" as "[_ Hn]". iExists old. by iFrame. }
      iExists e,after. iFrame. iPureIntro. apply pinned_failure. right.
      by exists i,acquired,failed.
    - iRight. iSplit; first done. iExists i,acquired,b,after. by iFrame.
  Qed.
End Pinned.
