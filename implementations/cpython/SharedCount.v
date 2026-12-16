From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment Immortal ReleaseCode Decrement Release CountWord.

Local Open Scope Z_scope.

(* A shared mortal reference remains live after decrement. The sign
   test also preserves an immortal count below the saturated maximum. *)
Definition shared_step n := if immortal n then n else n - 1.

Section Shared.
  Context `{!refinedcG Σ}.

  Definition count_words p n := (low_count p n ∗ upper_half p)%I.

  Definition decrement_code dec dealloc :=
    (∃ check, fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma can_release_mono dealloc p (P Q : iProp Σ) :
    can_release dealloc p P -∗ (P -∗ Q) -∗ can_release dealloc p Q.
  Proof.
    iIntros "(%n & %q & %Hn & Hcount & Hnext) Hk".
    iExists n, q. iFrame "Hcount". iSplit; first done.
    rewrite /release_next. destruct (immortal n).
    - iIntros "Hcount". iMod ("Hnext" with "Hcount") as "HP". iModIntro. by iApply "Hk".
    - case_decide.
      + iIntros "Hcount". iApply (wp_wand with "(Hnext Hcount)").
        iIntros (v) "HP". by iApply "Hk".
      + iIntros "Hcount". iMod ("Hnext" with "Hcount") as "HP". iModIntro. by iApply "Hk".
  Qed.

  Lemma can_release_shared dealloc p n :
    1 < n -> count_words p n -∗ can_release dealloc p (count_words p (shared_step n)).
  Proof.
    iIntros (Hlive) "[Hlo Hhi]".
    iAssert (⌜n ≤ max_int u32⌝)%I as %Hmax.
    { iDestruct "Hlo" as "(_ & _ & %v & %q & %Hv & _)".
      by iPureIntro; exact (proj2 (val_to_Z_in_range _ _ _ (proj1 Hv))). }
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hfull Hsplit]".
    have Hwrite : immortal n = false -> q = 1%Qp.
    { destruct Hq as [->| ->]; last done. by intros ?. }
    iExists n, q. iFrame "Hfull". iSplit; first by iPureIntro; split; [lia|done].
    rewrite /release_next /shared_step. destruct (immortal n) eqn:Hi.
    - iIntros "Hfull". iModIntro. iApply ("Hsplit" with "[] [] Hfull"); last done.
      iPureIntro. change (0 ≤ n ≤ max_int u32). lia.
    - rewrite decide_False; last lia. specialize (Hwrite eq_refl). subst q.
      iIntros "Hfull". iModIntro. iApply ("Hsplit" with "[] [] Hfull").
      + iPureIntro. change (0 ≤ n - 1 ≤ max_int u32). lia.
      + iPureIntro. by intros ->.
  Qed.

  Lemma wp_shared_step dec dealloc p n :
    1 < n -> decrement_code dec dealloc -∗ count_words p n -∗
    WP call_ptr dec p {{ _, count_words p (shared_step n) }}.
  Proof.
    iIntros (Hn) "(%check & Hdec & Hbit) Hwords".
    iApply (release_nonnull with "Hdec Hbit"). by iApply (can_release_shared with "Hwords").
  Qed.
End Shared.
