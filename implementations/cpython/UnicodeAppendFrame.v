From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells BytesConcatFrame UnicodeJoinFrame.

Local Open Scope string_scope.

Record ua_frame := UAFrame {
  ua_shared : uj_frame; ua_slot : loc; ua_clear : bc_pair
}.

Definition ua_blocks e s :=
  let u := ua_shared s in
  indexed_blocks (ua_body e) "p_left" "right" (ua_slot s) (uj_right u)
    [uj_result u; uj_left u; uj_b u; bc_old (ua_clear s); uj_n u;
      uj_a u; uj_blank u; uj_total u; bc_dst (ua_clear s); uj_m u].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ua_post s Φ r :=
    (ua_slot s ↦|void*| ∗ bc_temps (ua_clear s) ∗ uj_locals (ua_shared s) ∗ Φ r)%I.

  Definition ua_side s pv := (pointer_word (ua_slot s) pv ∗ bc_temps (ua_clear s))%I.
  Definition ua_initial s pv q :=
    (ua_side s pv ∗ pointer_word (uj_right (ua_shared s)) q ∗
      uj_left (ua_shared s) ↦|void*| ∗ uj_temps (ua_shared s))%I.

  Lemma wp_ua_frame api e pv q Φ :
    fntbl_entry api (ua_body e) -∗
    (∀ s, ua_initial s pv q -∗ WPs Goto "#0" {{ ua_blocks e s, ua_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (ua_body e) "p_left" "right" _ _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|r [|p [|y [|old [|n [|x [|z [|k [|dst [|m [|? ?]]]]]]]]]]]; try discriminate.
    set s := UAFrame (UJFrame p b r z n m k x y) a (BCPair dst old).
    iPoseProof ("Hbody" $! s with "[Ha Hb Hlocals]") as "Hdo".
    { rewrite /ua_initial /ua_side /bc_temps /uj_temps /uj_lengths /uj_maxima /s /indexed_locals /=.
      iDestruct "Hlocals" as "(Hr & Hp & Hy & Ho & Hn & Hx & Hz & Hk & Hd & Hm & _)".
      by iFrame. }
    iApply (wps_wand with "Hdo").
    iIntros (v) "(Ha & [Hd Ho] & (Hp & Hb & Hr & Hz & (Hn & Hm & Hk) & Hx & Hy) & Hpost)".
    rewrite /pair_post /indexed_locals /s /=. by iFrame.
  Qed.
End Frame.
