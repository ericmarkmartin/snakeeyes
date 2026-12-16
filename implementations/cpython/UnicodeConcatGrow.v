From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen UnicodeJoinFrame UnicodeConcatFrame
  UnicodeJoinMeasure UnicodeJoinCreate UnicodeJoinCopy UnicodeJoinRequest.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Grow.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ).

  Definition uc_output e p q n m Φ :=
    uj_fresh (uc_common e) p q n m (Φ (val_of_loc NULL_loc)) (λ r, Φ (val_of_loc r)).

  Lemma wps_uc_copy e s p q r n m Φ :
    uj_args s p q -∗ uj_blank s ↦|void*| -∗ uj_writing s r n m -∗
    uj_both (uc_common e) r p q n m (Φ (val_of_loc r)) -∗
    WPs Goto "#6" {{ uc_blocks e s, uc_post s Φ }}.
  Proof.
    iIntros "Hargs Hz Hready Hboth". uj_jump.
    iApply (wps_uj_both with "Hargs Hready Hboth").
    iIntros "Hargs (Hr & Hsizes & Hlimits) Hout". wps_bind.
    iApply (read_cursor with "Hr"). iIntros "Hr". iApply wps_return. iFrame "Hout".
    iApply (uj_close with "Hargs"). by iApply (uj_release_writing with "[$Hr $Hsizes $Hlimits] Hz").
  Qed.

  Lemma wps_uc_allocate e s p q n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    uj_args s p q -∗ uj_blank s ↦|void*| -∗ uj_result s ↦|void*| -∗
    uj_measured s n m -∗ uj_total s ↦|it_layout i64| -∗ uj_maxima s -∗
    uc_output e p q n m Φ -∗
    WPs Goto "#5" {{ uc_blocks e s, uc_post s Φ }}.
  Proof.
    iIntros (Hfit) "Hargs Hz Hr Hmeasured Hk Hlimits
      (%P & %c & %d & %R & %K & Hleft & Hright & HP & Hmake & Hnext)".
    uj_jump. iApply (wps_uj_sum _ _ _ _ _ _ Hfit with "Hmeasured Hk"). iIntros "Hsizes".
    iApply (wps_uj_create with "Hleft Hright Hargs [$Hr $Hsizes $Hlimits] HP Hmake"). iSplit.
    - iDestruct "Hnext" as "[Hfail _]". iIntros "Hargs Hready HP HR". uj_jump.
      iApply wps_return. iSplitR "HP HR Hfail"; last by iApply ("Hfail" with "HP HR").
      iApply (uj_close with "Hargs"). by iApply (uj_release_ready with "Hready Hz").
    - iDestruct "Hnext" as "[_ Hsuccess]". iIntros (r Hnz) "Hargs Hready HP HK". uj_jump.
      iApply (wps_uc_copy with "Hargs Hz Hready"). by iApply ("Hsuccess" with "[] HP HK").
  Qed.
End Grow.
