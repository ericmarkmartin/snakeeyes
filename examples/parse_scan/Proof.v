From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed ParseArgs ParseUnits
  ParseChoice ParseStrings ParseScalars ParseScan.
From SnakeEyes.CAPI Require Import Ternary Forward Stack StackThree Branch Reference
  AsciiConversion ParseArgs ParseUnits ParseProfile ParseChoice ParseScan.
From SnakeEyes.Examples.ParseScan Require Import Code.
Local Open Scope string_scope.
Local Open Scope list_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable sm : scalar_model W O E.
  Variable bm : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable address : B -> loc.
  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation parse := (scan_api sm bm runtime receiver address).
  Local Notation forward := (wp_mixed_for abi (model sm bm) runtime receiver
    (slot address) (permit bm)).

  Lemma wp_predicate_bytes client api :
    fntbl_entry client (impl_client_predicate_bytes api) -∗ parse false api -∗ parse false client.
  Proof.
    refine (forward (signature false) ["test";"out"] client api _ _); [done|check_forwarder].
  Qed.

  Lemma wp_predicate_counted client api :
    fntbl_entry client (impl_client_predicate_counted api) -∗ parse true api -∗ parse true client.
  Proof.
    refine (forward (signature true) ["test";"out";"n"] client api _ _); [done|check_forwarder].
  Qed.

  Theorem wp_truth_and_bytes client api h f p old t x y fmt w :
    Indexed.contents (arrays (ParseScalars.arguments sm)) TuplePayload w t = Some [x;y] ->
    matches_body [112;121] fmt -> safe sm bm x y w ->
    fntbl_entry client (impl_client_truth_and_bytes api) -∗ parse false api -∗
    input h t -∗ name f fmt -∗ cell p old -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{
      post sm bm runtime receiver address h f p old t x y fmt w }}.
  Proof.
    iIntros (Ht Hfmt Hsafe) "Hfn Hapi Hh Hfmt Hp Hw".
    iApply (wp_three_local (it_layout i32) "args" "fmt" "out" "test" with "Hfn");
      [done|done|done|].
    iIntros (a b c q Ha Hb Hc) "Ha Hb Hc Hq".
    iPoseProof (wp_test sm bm runtime receiver address api h f p old t x y fmt w q
      Ht Hfmt Hsafe with "Hapi Hh Hfmt Hp Hq Hw") as "H".
    iApply wps_goto. { rewrite /three_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb".
    iApply @wp_value. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "H"). iIntros (v) "[(%Hv & Hq & H)|(%Hv & %Hq & H)]".
    - iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
      iNext. iApply wps_return. by iFrame.
    - iDestruct "H" as (n z Hz) "[Hq H]". iApply wps_if; first exact Hv.
      simpl. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hq Hz with "Hq"). iIntros "Hq".
      iPoseProof (forget_int _ _ _ _ Hq Hz with "Hq") as "Hq".
      iApply wps_return. by iFrame.
  Qed.

  Theorem wp_changed_bytes client api h f p old t x y fmt w b mid key n ready first :
    Indexed.contents (arrays (ParseScalars.arguments sm)) TuplePayload w t = Some [x;y] ->
    matches_body [112;121] fmt ->
    (forall r after, truth sm x w r after -> r = Returned b /\ after = mid) ->
    (forall r after, borrow bm y mid r after -> r = Returned (key,n) /\ after = ready) ->
    strlen bm ready key = Some first ->
    fntbl_entry client (impl_client_truth_and_bytes api) -∗ parse false api -∗
    input h t -∗ name f fmt -∗ cell p old -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ v, input h t ∗ name f fmt ∗
      cell p (val_of_loc (address key)) ∗
      if (first =? n)%Z then ⌜val_to_Z v i32 = Some (truth_int IsTrue b)⌝ ∗ runtime ready None
      else ⌜val_to_Z v i32 = Some (-1)⌝ ∗ ∃ e after,
        ⌜report bm EmbeddedByteZero y ready e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Htest Hborrow Hlength) "Hfn Hapi Hh Hfmt Hp Hw".
    have Hsafe := ParseScan.readable sm bm x y w mid ready b key n first Htest Hborrow Hlength.
    iPoseProof (wp_truth_and_bytes client api h f p old t x y fmt w Ht Hfmt Hsafe
      with "Hfn Hapi Hh Hfmt Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r written after [Hrun Hv]) "[Hp Hw]".
    destruct (ParseScan.checked_result sm bm x y w mid ready b key n first Htest Hborrow Hlength
      r written after Hrun) as [-> Hr]. iFrame "Hp".
    destruct (first =? n)%Z.
    - destruct Hr as [-> ->]. by iFrame.
    - destruct Hr as (e & -> & Herr). iSplit; first done. iExists e,after. by iFrame.
  Qed.
End Clients.
