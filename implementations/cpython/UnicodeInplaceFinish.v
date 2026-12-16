From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UnicodeUnit
  UnicodeRecord UnicodeJoinProbe UnicodeAppendWidths UnicodeMoveFrame UnicodeMoveStore
  UnicodeInplaceFrame UnicodeInplaceMath UnicodeInplaceStart UnicodeInplaceCommit.
Require SnakeEyes.CPython.UnicodeWriteCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (R : iProp Σ).

  (* CPython checks the four-byte wchar_t bound after publishing
     the new pointer, updating length and writing the terminator.
     Even a negative return here can describe a changed object. *)
  Definition uin_final e n Φ :=
    if decide (n > uin_limit LongWidth) then uin_failure e Φ else Φ (i2v 0 i32).

  Definition uin_terminate e p r n R :=
    (∃ P width, uj_value P (call_ptr (um_kind e) p) i32 (unit_kind width) ∗ P ∗
       fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE ∗
       unit_address r width n ↦|it_layout (unit_type width)| ∗
       (P -∗ canonical_zero (unit_address r width n) width -∗ R))%I.

  Definition uin_length e p r n R :=
    (loc_in_bounds p 40 ∗ (p +ₗ 16) ↦|it_layout i64| ∗
      (integer_field (p +ₗ 16) i64 n -∗ uin_terminate e p r n R))%I.

  Lemma wps_uin_finish e s p n r Φ :
    uin_updated s p n r -∗ uin_length e p r n (uin_final e n Φ) -∗
    WPs Goto "#4" {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros "([Ha Hn] & Hsizes & Hh & Hd) (#Hbound & Hlen & Hterm)". indexed_jump.
    iApply (wps_um_length with "Ha Hn Hbound Hlen"). iIntros "Ha Hn Hlen".
    iDestruct ("Hterm" with "Hlen") as (P width) "(#Hkind & HP & Hwrite & Hcell & Hnext)".
    iPoseProof (ua_local _ (uin_p s) with "Hkind") as "#Hk".
    iApply (wps_um_zero e _ _ _
      ((pointer_word (uin_p s) p ∗ P) ∗ pointer_word (uin_data s) r)%I r width
      with "[] [] Hwrite [$Ha $HP $Hd] Hn Hcell").
    - iApply (uj_access with "[] Hk"). iIntros "!> [$ Hd] HX". by iFrame.
    - iIntros "!>" (Ψ) "[HX Hd] Hnext". iApply (read_cursor with "Hd").
      iIntros "Hd". by iApply ("Hnext" with "[$HX $Hd]").
    - iIntros "[[Ha HP] Hd] Hn Hzero". iSpecialize ("Hnext" with "HP Hzero").
      iDestruct (forget_word with "Hd") as "Hd". wps_bind.
      iApply (wp_uin_compare _ LongWidth _ _ emp%I with "[] Hn []");
        [iApply uin_wchar_width|done|].
      iIntros "Hn _". iEval (rewrite /uin_final) in "Hnext". case_bool_decide as Hover.
      + iEval (rewrite decide_True; last done) in "Hnext".
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
        by iApply (wps_uin_failure _ _ p n with "[$Ha $Hn $Hh $Hd $Hsizes] Hnext").
      + iEval (rewrite decide_False; last done) in "Hnext".
        iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
        iApply wps_return. by iApply (uin_finish _ p n with "[$Ha $Hn $Hsizes $Hh $Hd] Hnext").
  Qed.
End Finish.
