From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UnicodeAllocation
  UnicodeResizeGuard UnicodeResizeEntry UnicodeMoveFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fallback.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* resize_compact has its own modifiability check. A failed copy
     keeps the old reference. A successful copy releases it here,
     before returning the replacement address to the caller. *)
  Definition um_fallback e p n Φ :=
    ur_call (ur_copy (um_resize e)) p n
      (unicode_space (Φ (val_of_loc NULL_loc))
        (λ r, (WP call_ptr (ur_dec (um_resize e)) p {{ _, Φ (val_of_loc r) }})%I)).

  Lemma wps_um_copy e s p n Φ :
    um_saved s p n -∗ um_fallback e p n Φ -∗
    WPs Goto "#19" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "([Hp Hn] & (Ht & Hd & Hc & Hr) & Hsz) Hcopy".
    indexed_jump. wps_bind. iApply (wp_ur_local_call with "Hp Hn Hcopy").
    iIntros (v) "Hp Hn Hresult". iApply (wps_unicode_space with "Hc Hresult"). iSplit.
    - iIntros "Hc Hout". indexed_jump. iApply wps_return.
      by iApply (um_finish _ p n with "[$Hp $Hn $Ht $Hd $Hc $Hr $Hsz] Hout").
    - iIntros (r [Hnz Hc]) "Hc Hdec". indexed_jump. indexed_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iPoseProof (read_cursor (um_p s) p) as "#Hread".
      iPoseProof (read_cast with "Hread") as "#Hcast".
      iApply ("Hcast" with "Hp"). iIntros "Hp".
      iApply (wp_wand with "Hdec"). iIntros (w) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc". iApply wps_return.
      by iApply (um_finish _ p n with "[$Hp $Hn $Ht $Hd $Hc $Hr $Hsz] Hout").
  Qed.
End Fallback.
