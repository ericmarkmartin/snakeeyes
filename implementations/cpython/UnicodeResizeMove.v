From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Widen UnicodeAllocation
  UnicodeJoinProbe UnicodeAppendStore UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Move.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* resize_compact handles the lifetime of the old record. The
     caller's direct assignment must not release the old pointer. *)
  Definition ur_reallocated pv Φ :=
    unicode_space (Φ (i2v (-1) i32)) (λ r, ua_place pv r (Φ (i2v 0 i32))).

  Definition ur_writable e pv p n Φ :=
    (∃ P compact, uj_value P (call_ptr (ur_is_compact e) p) u32 (bool_to_Z compact) ∗ P ∗
      (P -∗ if compact then ur_call (ur_compact e) p n (ur_reallocated pv Φ)
            else ur_call (ur_inplace e) p n Φ))%I.

  Lemma wps_ur_move e s pv p n Φ :
    ur_saved s pv p n -∗ ur_temps s -∗ ur_call (ur_compact e) p n (ur_reallocated pv Φ) -∗
    WPs Goto "#5" {{ ur_blocks e s, ur_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hp & Ho) (Hz & Hsmall & Hc & Hfresh & Hm) Hmove".
    indexed_jump. wps_bind. iApply (wp_ur_local_call with "Hp Hb Hmove").
    iIntros (v) "Hp Hb Hspace". iApply (wps_unicode_space with "Hm Hspace"). iSplit.
    - iIntros "Hm Hout". indexed_jump. iApply wps_ur_fail.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] [$Hz $Hsmall $Hc $Hfresh $Hm] Hout").
    - iIntros (r [Hr Hm]) "Hm Hplace". indexed_jump. indexed_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Hm with "Hm"). iIntros "Hm".
      iDestruct (forget_pointer _ _ Hm with "Hm") as "Hm".
      iApply (wps_ua_place with "Ha Hplace"). iIntros "Ha Hout". iApply wps_return.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] [$Hz $Hsmall $Hc $Hfresh $Hm] Hout").
  Qed.

  Lemma wps_ur_writable e s pv p n Φ :
    ur_saved s pv p n -∗ ur_temps s -∗ ur_writable e pv p n Φ -∗
    WPs Goto "#3" {{ ur_blocks e s, ur_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hp & Ho) Htemps (%P & %compact & #Hread & HP & Hnext)".
    iPoseProof (read_uj_value _ _ (ur_left s) with "Hread") as "#Hlocal".
    indexed_jump. wps_bind. iApply ("Hlocal" with "[$Hp $HP]"). iIntros (v Hv) "[Hp HP]".
    iSpecialize ("Hnext" with "HP"). destruct compact.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_ur_move _ _ _ p n with "[$Ha $Hb $Hp $Ho] Htemps Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
      wps_bind. iApply (wp_ur_local_call with "Hp Hb Hnext").
      iIntros (r) "Hp Hb Hout". iApply wps_return.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hout").
  Qed.
End Move.
