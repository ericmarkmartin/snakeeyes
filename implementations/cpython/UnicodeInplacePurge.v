From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells TruthOps ShortCircuit
  UnicodeUnit UnicodeAllocationMath UnicodeAppendWidths UnicodeMoveFrame UnicodeMoveCache
  UnicodeInplaceFrame UnicodeInplaceMath UnicodeInplaceStart.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Purge.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Definition uin_ready s p n d size shared :=
    (uin_args s p n ∗ integer_field (uin_size s) i64 size ∗ uin_width s ↦|it_layout i64| ∗
      integer_field (uin_share s) i32 (bool_to_Z shared) ∗ pointer_word (uin_data s) d)%I.

  Definition uin_prepare e p (shared : bool) R :=
    if shared then R else um_purge e p R.

  (* When the cache is the data buffer, the right side of &&
     must not run and no old pointer is freed separately. *)
  Lemma wps_uin_prepare e s p n d width shared R Φ :
    0 < n -> n ≤ uin_limit width ->
    uin_measured s p n d width shared -∗ uin_prepare e p shared R -∗
    (uin_ready s p n d (uin_sizeof width n) shared -∗ R -∗
      WPs Goto "#2" {{ uin_blocks e s, uin_post s Φ }}) -∗
    WPs Goto "#1" {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros (Hn Hfit) "([Ha Hn] & Hx & Hw & Hh & Hd) Hpurge Hnext".
    have [Hsucc [Hmul _]] := uin_fits width n Hn Hfit.
    indexed_jump. wps_bind.
    iApply (wp_payload_math _ _ _ _ _ Hsucc Hmul with "Hn Hw"). iIntros (v Hv) "Hn Hw".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hx"). iIntros "Hx".
    iDestruct (forget_integer with "Hw") as "Hw".
    wps_bind. iApply wp_and_left. iApply wp_right_operand.
    iApply (wp_read_integer with "Hh"). iIntros (h Hh) "Hh".
    iApply (wp_int_eq (i2v 0 i32) _ i32 0 _ _ ltac:(done) Hh). iNext.
    destruct shared.
    - iApply wp_and_false. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      indexed_jump. by iApply ("Hnext" with "[$Ha $Hn $Hx $Hw $Hh $Hd] Hpurge").
    - iDestruct "Hpurge" as (P sep) "(#Htest & HP & Hfinish)".
      iPoseProof (ua_local _ (uin_p s) p P i32 (bool_to_Z sep) with "Htest") as "#Hread".
      iApply wp_and_true. iApply ("Hread" with "[$Ha $HP]"). iIntros (z Hz) "[Ha HP]".
      iSpecialize ("Hfinish" with "HP"). iApply (wp_if_int _ _ _ _ _ _ Hz).
      destruct sep; iApply @wp_value.
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump.
        iApply (wps_um_flush _ _ _ _ _ _ _ with "Ha Hfinish"). iIntros "Ha HR".
        by iApply ("Hnext" with "[$Ha $Hn $Hx $Hw $Hh $Hd] HR").
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
        by iApply ("Hnext" with "[$Ha $Hn $Hx $Hw $Hh $Hd] Hfinish").
  Qed.
End Purge.
