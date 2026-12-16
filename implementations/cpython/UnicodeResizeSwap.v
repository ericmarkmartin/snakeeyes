From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed TwoArgs Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Start UnicodeAllocation
  SetSlot UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Swap.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ur_shrink_zero e pv Φ :=
    (WP Call (Val (uj_empty (ur_common e))) [] {{ v,
      ∃ z, ⌜v = val_of_loc z⌝ ∗ set_slot (ur_dec e) pv z (Φ (i2v 0 i32)) }})%I.

  Definition ur_copied e pv Φ :=
    unicode_space (Φ (i2v (-1) i32)) (λ r, set_slot (ur_dec e) pv r (Φ (i2v 0 i32))).

  Lemma wps_ur_zero e s pv p n Φ :
    ur_saved s pv p n -∗ ur_temps s -∗ ur_shrink_zero e pv Φ -∗
    WPs Goto "#18" {{ ur_blocks e s, ur_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hp & Ho) (Hz & Hsmall & Hrest) Hget".
    indexed_jump. wps_bind. iApply (wp_wand with "Hget"). iIntros (v) "(%z & -> & Hset)".
    iApply (wps_set_word with "Hz"). iIntros "Hz". indexed_jump.
    iApply (wps_set_local_ref with "Ha Hz Hsmall Hset").
    iIntros "Ha Hz Hsmall Hout". indexed_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    indexed_jump. iApply wps_return.
    by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] [$Hz $Hsmall $Hrest] Hout").
  Qed.

  (* A failed copy returns -1 directly. Only the successful path
     performs Py_SETREF, storing the copy before the release. *)
  Lemma wps_ur_copy e s pv p n Φ :
    ur_saved s pv p n -∗ ur_temps s -∗ ur_call (ur_copy e) p n (ur_copied e pv Φ) -∗
    WPs Goto "#10" {{ ur_blocks e s, ur_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hp & Ho) (Hz & Hsmall & Hc & Hfresh & Hm) Hcopy".
    indexed_jump. wps_bind. iApply (wp_ur_local_call with "Hp Hb Hcopy").
    iIntros (v) "Hp Hb Hspace". iApply (wps_unicode_space with "Hc Hspace"). iSplit.
    - iIntros "Hc Hout". indexed_jump. iApply wps_ur_fail.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] [$Hz $Hsmall $Hc $Hfresh $Hm] Hout").
    - iIntros (r [Hr Hc]) "Hc Hset". indexed_jump. indexed_jump. indexed_jump.
      iApply (wps_set_local_ref _ _ _ _ r with "Ha [$Hc] Hfresh Hset"); first done.
      iIntros "Ha Hc Hfresh Hout". indexed_jump. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. iApply wps_return.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] [$Hz $Hsmall $Hc $Hfresh $Hm] Hout").
  Qed.
End Swap.
