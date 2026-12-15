From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed ParseArgs ParseUnits
  ParseChoice ParseStrings ParseScalars ParseScan.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseChoice.
From SnakeEyes.CAPI Require Import Reference AsciiConversion ParseArgs ParseUnits ParseProfile ParseChoice.
Require SnakeEyes.CAPI.ParseScalars SnakeEyes.CAPI.ParseStrings.

Definition abi := ParseChoice.combine scalars strings.
Definition signature (counted : bool) := [inl ParseScalars.IntOut;inr (ParseStrings.BytePtr,counted)].

Section Pair.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable sm : scalar_model W O E.
  Variable bm : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable address : B -> loc.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation pointer := (ParseStrings.pointer_value address).

  Definition slot := mixed_slot ParseScalars.scalar_slot (ParseStrings.slot address).
  Definition scan_api c := mixed_api_for abi (model sm bm) runtime receiver slot
    (permit bm) (signature c).

  Definition post h f p old t x y fmt w (v : val) :=
    (input h t ∗ name f fmt ∗ ∃ out written after,
      ⌜ParseScan.checked sm bm x y w out written after ∧
        val_to_Z v i32 = Some (encode_result (truth_int IsTrue) (-1) out).1⌝ ∗
      cell p (pointer old written) ∗ runtime after (pending out))%I.

  Lemma wp_test api h f p old t x y fmt w q :
    Indexed.contents (arrays (ParseScalars.arguments sm)) TuplePayload w t = Some [x;y] ->
    matches_body [112;121] fmt -> safe sm bm x y w ->
    scan_api false api -∗ input h t -∗ name f fmt -∗ cell p old -∗ q ↦|it_layout i32| -∗
    runtime w None -∗
    WP Call (Val api) [Val h;Val f.1;Val q;Val p] {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ q ↦|it_layout i32| ∗ post h f p old t x y fmt w (i2v (-1) i32)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ ⌜has_layout_loc q (it_layout i32)⌝ ∗
        ∃ n z, ⌜val_to_Z z i32 = Some n⌝ ∗ q ↦ z ∗ post h f p old t x y fmt w z) }}.
  Proof.
    iIntros (Ht Hfmt Hsafe) "Hapi Hh Hfmt Hp Hq Hw".
    iDestruct "Hq" as (prev Hval Hq) "Hq".
    pose d := ParseStrings.Output (binary false) p old None.
    have Hadmit : safe_profile (model sm bm) (permit bm) 2 w t 2 (units false)
        [inl (Predicate,q,prev);inr d] fmt.
    { split.
      - repeat split; try done. change (2 <= 8)%nat. lia.
      - by apply (proj2 (admission sm bm t false x y w Ht)). }
    iPoseProof (wp_two_for (spread abi) (shape abi (signature false)) (model sm bm)
      runtime input slot (safe_profile (model sm bm) (permit bm) 2)
      api h f (inl (Predicate,q,prev)) (inr d) t (inl Predicate) (inr (binary false))
      x y fmt w Ht Hadmit eq_refl with "Hapi Hh Hfmt [Hq] [Hp] Hw") as "H".
    { by iFrame. }
    { rewrite /slot /mixed_slot /ParseStrings.slot /ParseStrings.cells /d /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Hh & Hfmt & H)".
    iDestruct "H" as (r after [Hv Hrun]) "[Hd Hw]".
    apply (parsed sm bm false) in Hrun as [(e & Htest & ->)|(b & mid & out & Htest & Ho & ->)].
    - iDestruct "Hd" as "([_ Hq] & [_ [Hp _]] & _)".
      iLeft. iSplit; first done. iSplitL "Hq".
      { iDestruct "Hq" as "[_ Hq]". iExists prev. by iFrame. }
      iFrame "Hh Hfmt". iExists (Raised e),None,after. iFrame.
      iPureIntro. split; last done. left. by exists e.
    - iDestruct "Hd" as "([_ Hq] & Hp & _)".
      iDestruct "Hq" as "[%Hl Hq]". iDestruct "Hq" as (z Hz) "Hq".
      destruct out as [[value flag]|[partial e]].
      + iDestruct "Hp" as "[_ [Hp _]]". iRight. do 2 (iSplit; first done).
        iExists (truth_int IsTrue b),z. iFrame "Hq Hh Hfmt".
        iSplit; first done. iExists (Returned b),(Some value),after. iFrame.
        iPureIntro. split; last done. right. by exists b,mid,(Returned (value,flag)).
      + iLeft. iSplit; first done. iSplitL "Hq".
        { have Hlen := val_to_Z_length _ _ _ Hz. iExists z. by iFrame. }
        iFrame "Hh Hfmt". iExists (Raised e),partial,after. iFrame "Hw".
        iSplit; first by iPureIntro; split; [right; exists b,mid,(Raised (partial,e))|].
        destruct partial; iDestruct "Hp" as "[_ [Hp _]]"; done.
  Qed.
End Pair.
