From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment Immortal CountWord Decrement ReleaseCode.

Local Open Scope Z_scope.

Definition after_shared_release n := if immortal n then n else n - 1.

Section Drop.
  Context `{!refinedcG Σ}.

  (* A shared count cannot run the finalizer. The checked unsigned
     sign-bit helper also covers the immortal half of the low word. *)
  Lemma wp_shared_release api dealloc check p n :
    1 < n ->
    fntbl_entry api (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗ low_count p n -∗ upper_half p -∗
    WP call_ptr api p {{ _, low_count p (after_shared_release n) ∗ upper_half p }}.
  Proof.
    iIntros (Hn) "Hdec Hcheck Hlo Hhi".
    iAssert (⌜n ∈ u32⌝)%I as %Hrange.
    { iDestruct "Hlo" as "(_ & _ & %v & %q & [%Hv _] & _)".
      iPureIntro. by eapply val_to_Z_in_range. }
    iDestruct (join_count with "Hlo Hhi") as (q Hq) "[Hcount Hback]".
    have Hpos : 0 < n ≤ max_int u32 by destruct Hrange; lia.
    have Hfull : immortal n = false -> q = 1%Qp by destruct Hq as [->|Hq].
    iApply (wp_decrement_bit _ _ _ _ _ _ _ Hpos Hfull with "Hdec Hcheck Hcount").
    rewrite /release_next /after_shared_release.
    destruct (immortal n) eqn:Himm.
    - iIntros "Hcount". iModIntro. by iApply ("Hback" with "[] [] Hcount").
    - rewrite decide_False; last lia. iIntros "Hcount". iModIntro.
      have Hsat : n ≠ max_int u32 by intros ->.
      specialize (Hfull eq_refl). subst q.
      iApply ("Hback" with "[] [] Hcount"); last by iPureIntro; intros Hcontra; contradiction.
      iPureIntro. change (0 ≤ n - 1 ≤ max_int u32). lia.
  Qed.
End Drop.
