From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StringBuffers Indexed
  BufferAccess ParseArgs ParseUnits ParseStrings.
From SnakeEyes.CAPI Require Import Ternary Forward Stack StackThree Branch Reference
  AsciiConversion ParseArgs ParseUnits ParseProfile ParseStrings.
Require SnakeEyes.CAPI.Ssize.
From SnakeEyes.Examples.ParseBinary Require Import Code.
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

  Lemma wp_binary client api :
    fntbl_entry client (impl_client_binary api) -∗
    parse [(BytePtr,false)] api -∗ parse [(BytePtr,false)] client.
  Proof.
    apply (transfer [(BytePtr,false)] ["out"] client api);
      [done|check_forwarder].
  Qed.

  Lemma wp_counted_binary client api :
    fntbl_entry client (impl_client_counted_binary api) -∗
    parse [(BytePtr,true)] api -∗ parse [(BytePtr,true)] client.
  Proof.
    apply (transfer [(BytePtr,true)] ["out";"size"] client api);
      [done|check_forwarder].
  Qed.

  (* In y, convertbuffer publishes the borrow before strlen runs. *)
  Theorem wp_late_zero client api h f p prev t x fmt w key n mid first :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [121] fmt ->
    (forall out ready, borrow m x w out ready -> out = Returned (key,n) /\ ready = mid) ->
    strlen m mid key = Some first -> first ≠ n ->
    fntbl_entry client (impl_client_binary api) -∗ parse [(BytePtr,false)] api -∗
    input h t -∗ name f fmt -∗ cell p prev -∗ runtime w None -∗
    WP Call (Val client) [Val h; Val f.1; Val p] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      input h t ∗ name f fmt ∗ cell p (val_of_loc (address key)) ∗
      ∃ e after, ⌜report m EmbeddedByteZero x mid e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hborrow Hscan Hne) "Hfn Hapi Ht Hfmt Hp Hw".
    iPoseProof (wp_binary with "Hfn Hapi") as "Hparse".
    have Hsafe : scan_safe m x w.
    { intros k z after H. destruct (Hborrow _ _ H) as [[= -> ->] ->]. by exists first. }
    iPoseProof (wp_string m runtime receiver address client h f (Output (Format Binary false)
      p prev None) t x fmt w Ht Hfmt eq_refl Hsafe with "Hparse Ht Hfmt [Hp] Hw") as "H";
      first by rewrite /cells /=; iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hstep]) "[[Hp _] Hw]".
    destruct (binary_embedded m x w key n mid first r after Hscan Hne Hborrow Hstep)
      as (e & -> & Herr).
    iSplit; first done. iFrame "Hp". iExists e,after. by iFrame.
  Qed.

  Theorem wp_rejected_exporter client api h f p q prev old t x k fmt w :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [121;35] fmt -> release_slot (exports m) w x = Some k ->
    fntbl_entry client (impl_client_counted_binary api) -∗ parse [(BytePtr,true)] api -∗
    input h t -∗ name f fmt -∗ cell p prev -∗ Ssize.output q old None -∗ runtime w None -∗
    WP Call (Val client) [Val h; Val f.1; Val p; Val q] {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      input h t ∗ name f fmt ∗ cell p (val_of_loc NULL_loc) ∗ Ssize.output q old None ∗
      ∃ e after, ⌜report m NeedSimpleBuffer x w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hrelease) "Hfn Hapi Ht Hfmt Hp Hq Hw".
    iPoseProof (wp_counted_binary with "Hfn Hapi") as "Hparse".
    iPoseProof (wp_string m runtime receiver address client h f (Output (Format Binary true)
      p prev (Some (q,old))) t x fmt w Ht Hfmt eq_refl I with "Hparse Ht Hfmt [Hp Hq] Hw")
      as "H"; first by rewrite /cells /=; iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hstep]) "[[Hp Hq] Hw]".
    apply (cannot_borrow m (Format Binary true) x w k r after eq_refl Hrelease) in Hstep
      as (e & -> & Herr).
    iSplit; first done. iFrame "Hp Hq". iExists e,after. by iFrame.
  Qed.
End Clients.
