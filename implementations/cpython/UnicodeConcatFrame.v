From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary TwoArgs.
From SnakeEyes.CPython Require Import ReserveCells UnicodeJoinFrame.

Local Open Scope string_scope.

Definition uc_blocks e s :=
  indexed_blocks (uc_body e) "left" "right" (uj_left s) (uj_right s)
    [uj_result s; uj_b s; uj_n s; uj_a s; uj_blank s; uj_total s; uj_m s].

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition uc_post s Φ r := (uj_locals s ∗ Φ r)%I.

  Lemma wp_uc_frame api e p q Φ :
    fntbl_entry api (uc_body e) -∗
    (∀ s, uj_args s p q -∗ uj_temps s -∗
      WPs Goto "#0" {{ uc_blocks e s, uc_post s Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_pair_frame (uc_body e) "left" "right" _ _ _ _ eq_refl eq_refl with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|r [|y [|n [|x [|z [|k [|m [|? ?]]]]]]]]; try discriminate.
    set s := UJFrame a b r z n m k x y.
    iPoseProof ("Hbody" $! s with "[$Ha $Hb] [Hlocals]") as "Hdo"; [done| |].
    { rewrite /uj_temps /uj_lengths /uj_maxima /s /indexed_locals /=.
      iDestruct "Hlocals" as "(Hr & Hy & Hn & Hx & Hz & Hk & Hm & _)". by iFrame. }
    iApply (wps_wand with "Hdo"). iIntros (v) "[(Ha & Hb & Hr & Hz & (Hn & Hm & Hk) & Hx & Hy) Hpost]".
    rewrite /pair_post /indexed_locals /s /=. by iFrame.
  Qed.
End Frame.
