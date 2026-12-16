From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells Probe Increment CountWord
  BytesConcatFrame BytesConcatEntry BytesConcatGuard BytesConcatShared.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_bc_dispatch api e pv p q n R exact Φ :
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_if_unique e p n R exact -∗
    pointer_word pv p -∗ loc_in_bounds q 0 -∗ low_count p n -∗ upper_half p -∗ R -∗
    (∀ s, low_count p n -∗ upper_half p -∗ R -∗
      pointer_word (bc_left s) pv -∗ pointer_word (bc_right s) q -∗ bc_locals s -∗
      pointer_word pv p -∗ WPs Goto (if bool_decide (n = 1) && exact then "#3" else "#23")
        {{ bc_blocks e s, bc_post s Φ }}) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros "Hfn Hcount Htest Hp #Hq Hlo Hhi HR Hbody".
    iAssert (loc_in_bounds p 0) as "#Hbound".
    { iDestruct "Hlo" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_bc_present with "Hfn Hp Hbound Hq").
    iIntros (s) "Ha Hb Hs Hp". bc_jump. wps_bind.
    iPoseProof (read_bc_guard _ (bc_left s) pv with "Hcount Htest") as "#Hcheck".
    iApply ("Hcheck" with "[$Ha $Hp $Hlo $Hhi $HR]").
    iIntros (v Hv) "(Ha & Hp & Hlo & Hhi & HR)".
    iApply wps_if; first exact Hv.
    iSpecialize ("Hbody" $! s with "Hlo Hhi HR Ha Hb Hs Hp").
    by destruct (bool_decide (n = 1) && exact).
  Qed.

  Theorem wp_PyBytes_Concat_shared api e pv p q n R exact Φ :
    (n ≠ 1 ∨ exact = false) ->
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    bc_if_unique e p n R exact -∗
    pointer_word pv p -∗ loc_in_bounds q 0 -∗ low_count p n -∗ upper_half p -∗ R -∗
    (low_count p n -∗ upper_half p -∗ R -∗ bc_shared e pv p q Φ) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros (Hcase) "Hfn Hcount Htest Hp Hq Hlo Hhi HR Hbody".
    iApply (wp_bc_dispatch with "Hfn Hcount Htest Hp Hq Hlo Hhi HR").
    iIntros (s) "Hlo Hhi HR Ha Hb Hs Hp".
    have -> : (bool_decide (n = 1) && exact) = false.
    { destruct Hcase as [Hne | ->]; [by rewrite bool_decide_false|apply andb_false_r]. }
    by iApply (wps_bc_shared with "Ha Hb Hs Hp (Hbody Hlo Hhi HR)").
  Qed.

  Corollary wp_bc_many api e pv p q n Φ :
    n ≠ 1 ->
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    pointer_word pv p -∗ loc_in_bounds q 0 -∗ low_count p n -∗ upper_half p -∗
    (low_count p n -∗ upper_half p -∗ bc_shared e pv p q Φ) -∗
    WP call_pair api pv q {{ Φ }}.
  Proof.
    iIntros (Hn) "Hfn Hcount Hp Hq Hlo Hhi Hbody".
    iApply (wp_PyBytes_Concat_shared _ _ _ _ _ _ emp%I false _ (or_introl Hn)
      with "Hfn Hcount [] Hp Hq Hlo Hhi []"); [|done|].
    - iIntros "!>" (H). contradiction.
    - iIntros "Hlo Hhi _". by iApply ("Hbody" with "Hlo Hhi").
  Qed.
End Dispatch.
