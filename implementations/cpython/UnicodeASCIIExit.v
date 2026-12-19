From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Branch.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell UnicodeASCIIFrame
  UnicodeASCIIRight UnicodeASCIICursor UnicodeASCIIGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Done.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (P : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_uca_exit e a b f p q β bs i c y P n Φ :
    0 ≤ i -> (bs ++ [byte0]) !! Z.to_nat i = Some y ->
    reads_size P (call_ptr (uca_length e) p) n -∗
    pointer_word a p -∗ P -∗ integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
    (pointer_word a p -∗ P -∗ integer_field (f "chr") u32 c -∗ uca_right b (f "i") q β bs i -∗
      Φ (i2v (uca_stop n i c (byte_val y)) i32)) -∗
    WPs Goto "#27" {{ uca_blocks e a b f, Φ }}.
  Proof.
    iIntros (Hi Hlookup) "#Hlen Ha HP Hc (Hb & Hi & Hstr) Hnext".
    iPoseProof (read_uca_longer e a f p P n i c with "Hlen") as "#Hgt".
    uca_go. uca_go. wps_bind. iApply ("Hgt" with "[$Ha $HP $Hi $Hc]").
    iIntros (v Hv) "(Ha & HP & Hi & Hc)". iApply wps_if; first exact Hv.
    iEval (rewrite /uca_stop) in "Hnext". destruct (uca_left_longer n i c).
    - uca_go. iApply wps_return. by iApply ("Hnext" with "Ha HP Hc [$Hb $Hi $Hstr]").
    - uca_go. uca_go. wps_bind.
      iApply (read_uca_octet _ _ _ _ _ _ _ Hi Hlookup with "[$Hb $Hi $Hstr]").
      iIntros (w Hw) "HR". iApply wps_if; first exact Hw.
      destruct (bool_decide (byte_val y ≠ 0)).
      + uca_go. wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. by iApply ("Hnext" with "Ha HP Hc HR").
      + uca_go. uca_go. iApply wps_return. by iApply ("Hnext" with "Ha HP Hc HR").
  Qed.
End Done.
