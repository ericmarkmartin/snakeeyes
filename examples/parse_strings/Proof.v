From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StringBuffers Indexed
  BufferAccess ParseArgs ParseUnits ParsePair ParseStrings.
From SnakeEyes.Iris Require Import ParseUnits ParseStrings.
From SnakeEyes.CAPI Require Import Ternary Forward Stack StackThree Branch Reference
  AsciiConversion ParseArgs ParseUnits ParseProfile ParseStrings.
Require SnakeEyes.CAPI.Ssize.
From SnakeEyes.Examples.ParseStrings Require Import Code.
Local Open Scope string_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable address : B -> loc.
  Local Notation parse := (string_api m runtime receiver address).
  Local Notation transfer := (wp_forward_strings m runtime receiver address).
  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Lemma wp_text client api :
    fntbl_entry client (impl_client_text api) -∗
    parse [(TextPtr,false)] api -∗ parse [(TextPtr,false)] client.
  Proof.
    apply (transfer [(TextPtr,false)] ["out"] client api);
      [done|check_forwarder].
  Qed.

  Lemma wp_counted_text client api :
    fntbl_entry client (impl_client_counted_text api) -∗
    parse [(TextPtr,true)] api -∗ parse [(TextPtr,true)] client.
  Proof.
    apply (transfer [(TextPtr,true)] ["out";"size"] client api);
      [done|check_forwarder].
  Qed.

  Lemma wp_text_pair client api :
    fntbl_entry client (impl_client_text_pair api) -∗
    parse [(TextPtr,true);(TextPtr,false)] api -∗ parse [(TextPtr,true);(TextPtr,false)] client.
  Proof.
    apply (transfer [(TextPtr,true);(TextPtr,false)] ["first";"size";"second"] client api);
      [done|check_forwarder].
  Qed.

  Theorem wp_text_size client api h f a p prev t x fmt w :
    pointer_kind a = TextPtr -> counted a = true ->
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    fntbl_entry client (impl_client_text_size api) -∗ parse [(TextPtr,true)] api -∗
    input h t -∗ name f fmt -∗ cell p prev -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p
      {{ counted_post m runtime receiver address h f a p prev t x fmt w }}.
  Proof.
    iIntros (Hkind Hcount Ht Hfmt) "Hfn Hapi Ht Hfmt Hp Hw".
    iApply (wp_three_local (it_layout ssize_t) "args" "fmt" "out" "size" with "Hfn");
      [done|done|done|].
    iIntros (l k j q Hl Hk Hj) "Hl Hk Hj Hq".
    iEval (rewrite -Hkind) in "Hapi".
    iPoseProof (wp_counted_call m runtime receiver address api h f a p prev t x fmt w q
      Hcount Ht Hfmt with "Hapi Ht Hfmt Hp Hq Hw") as "H".
    iApply wps_goto. { rewrite /three_local_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hl with "Hl"). iIntros "Hl".
    iApply (wp_ptr_local _ _ _ Hk with "Hk"). iIntros "Hk".
    iApply (wp_ptr_local _ _ _ Hj with "Hj"). iIntros "Hj".
    iDestruct (forget_pointer _ _ Hl with "Hl") as "Hl".
    iDestruct (forget_pointer _ _ Hk with "Hk") as "Hk".
    iDestruct (forget_pointer _ _ Hj with "Hj") as "Hj".
    iApply @wp_value. iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as "[(%Hv & Hq & H)|(%Hv & %Hq & H)]".
    - iApply wps_if; first exact Hv. simpl.
      do 2 (iApply wps_goto; [rewrite lookup_fmap; reflexivity|iNext; simpl]).
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_operand.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
      iApply wps_return. by iFrame.
    - iDestruct "H" as (n z Hz) "[Hq H]".
      iApply wps_if; first exact Hv. simpl. iApply wps_goto.
      { rewrite lookup_fmap. reflexivity. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hq Hz with "Hq"). iIntros "Hq".
      iDestruct (forget_int _ _ _ _ Hq Hz with "Hq") as "Hq".
      iApply wps_return. by iFrame.
  Qed.

  Corollary wp_nullable_none client api h f p prev t x fmt w :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [122;35] fmt -> is_none m x = true ->
    fntbl_entry client (impl_client_text_size api) -∗ parse [(TextPtr,true)] api -∗
    input h t -∗ name f fmt -∗ cell p prev -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ v, ⌜val_to_Z v ssize_t = Some 0⌝ ∗
      input h t ∗ name f fmt ∗ cell p (val_of_loc NULL_loc) ∗ runtime w None }}.
  Proof.
    iIntros (Ht Hfmt Hnone) "Hfn Hapi Ht Hfmt Hp Hw".
    iPoseProof (wp_text_size client api h f (Format Nullable true) p prev t x fmt w
      eq_refl eq_refl Ht Hfmt with "Hfn Hapi Ht Hfmt Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hstep Hv]) "[Hp Hw]".
    rewrite /convert /route /choose Hnone in Hstep. destruct Hstep as [-> ->]. by iFrame.
  Qed.

  Corollary wp_utf8_length client api h f p prev t x fmt w key data s :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [115;35] fmt ->
    payload (strings (codecs (views m))) w x = Some s ->
    utf8_cache (strings (codecs (views m))) w x = Some data ->
    location (views m) UTF8View w x = Some key ->
    fntbl_entry client (impl_client_text_size api) -∗ parse [(TextPtr,true)] api -∗
    input h t -∗ name f fmt -∗ cell p prev -∗ runtime w None -∗
    WP call_three client h (val_of_loc f.1) p {{ v,
      ⌜val_to_Z v ssize_t = Some (character_count data)⌝ ∗
      input h t ∗ name f fmt ∗ cell p (val_of_loc (address key)) ∗ runtime w None }}.
  Proof.
    iIntros (Ht Hfmt Hs Hdata Haddr) "Hfn Hapi Ht Hfmt Hp Hw".
    iPoseProof (wp_text_size client api h f (Format TextOnly true) p prev t x fmt w
      eq_refl eq_refl Ht Hfmt with "Hfn Hapi Ht Hfmt Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hstep Hv]) "[Hp Hw]".
    have Hroute : route m (Format TextOnly true) x w = UnicodeInput by rewrite /route Hs.
    apply (unicode_cached m _ x w key data s r after Hroute Hs Hdata Haddr) in Hstep.
    destruct Hstep as [-> ->]. by iFrame.
  Qed.

  (* Two occurrences of the same string. The first accepts an embedded
     zero because it is counted. The second rejects the same cached
     bytes and preserves its previous pointer. *)
  Theorem wp_counted_then_plain client api h f p q z prev old saved t x w key data s :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x;x] ->
    payload (strings (codecs (views m))) w x = Some s ->
    utf8_cache (strings (codecs (views m))) w x = Some data ->
    location (views m) UTF8View w x = Some key -> existsb (Z.eqb 0) data = true ->
    fntbl_entry client (impl_client_text_pair api) -∗
    parse [(TextPtr,true);(TextPtr,false)] api -∗
    input h t -∗ name f [115;35;115] -∗ cell p prev -∗ Ssize.output q old None -∗
    cell z saved -∗ runtime w None -∗
    WP Call (Val client) [Val h; Val f.1; Val p; Val q; Val z] {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f [115;35;115] ∗
      cell p (val_of_loc (address key)) ∗ Ssize.number q (character_count data) ∗
      cell z saved ∗ ∃ e after, ⌜report m EmbeddedTextZero x w e after⌝ ∗
        runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hs Hdata Haddr Hzero) "Hfn Hapi Ht Hfmt Hp Hq Hz Hw".
    iPoseProof (wp_text_pair with "Hfn Hapi") as "Hparse".
    set (a := Format TextOnly true). set (b := Format TextOnly false).
    set (d := Output a p prev (Some (q,old))). set (d' := Output b z saved None).
    have Hadmit : admitted m 2 w t 2 [a;b] [d;d'] [115;35;115].
    { split.
      - rewrite /profile /valid /body /=. repeat split; try done; try by left.
        change (2 <= 8)%nat. lia.
      - intros xs ready H. rewrite /preflight /borrowed_strings /= Ht in H.
        destruct H as [[= ->] ->]. split; first done.
        intros y reg mid _. split; done. }
    iPoseProof (wp_two_for spread (shape [(TextPtr,true);(TextPtr,false)])
      (borrowed_strings m) runtime input (slot address) (admitted m 2)
      client h f d d' t a b x x [115;35;115] w Ht Hadmit eq_refl
      with "Hparse Ht Hfmt [Hp Hq] [Hz] Hw") as "H".
    { rewrite /slot /cells /d /=. by iFrame. }
    { rewrite /slot /cells /d' /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hpair]) "[Hslots Hw]".
    have Ha out ready : convert m a x w out ready ->
        out = Returned ((Some key,Some (character_count data)),false) ∧ ready = w.
    { have Hr : route m a x w = UnicodeInput by rewrite /route Hs.
      by rewrite (unicode_cached m a x w key data s out ready Hr Hs Hdata Haddr). }
    have Hb out failed : convert m b x w out failed ->
        exists e, out = Raised (None,e) /\ report m EmbeddedTextZero x w e failed.
    { have Hr : route m b x w = UnicodeInput by rewrite /route Hs.
      by rewrite (unicode_cached m b x w key data s out failed Hr Hs Hdata Haddr)
        /finish_text /b /= Hzero. }
    destruct (second_rejected (borrowed_strings m) a b x x w _ false w None
      (report m EmbeddedTextZero x w) r after Ha Hb Hpair) as (e & failed & -> & He & ->).
    iDestruct "Hslots" as "[[_ [Hp Hq]] [[_ [Hz _]] _]]".
    iSplit; first done. iFrame "Hp Hq Hz". iExists e, failed. by iFrame.
  Qed.
End Clients.
