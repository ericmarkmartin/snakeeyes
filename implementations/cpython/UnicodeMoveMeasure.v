From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell TruthOps UnicodeClass
  UnicodeAllocationMath UnicodeJoinProbe UnicodeAppendWidths UnicodeMoveFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Measure.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P : iProp Σ).

  Definition um_observe e p c P :=
    (uj_value P (call_ptr (um_kind e) p) i32 (class_kind c) ∗
      uj_value P (call_ptr (um_ascii e) p) u32 (bool_to_Z (class_ascii c)))%I.

  Lemma wps_um_header e s c Φ :
    um_header s ↦|it_layout i64| -∗
    (integer_field (um_header s) i64 (class_header c) -∗
      WPs Goto "#2" {{ um_blocks e s, um_post s Φ }}) -∗
    WPs (if class_ascii c then Goto "#17" else Goto "#18") {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "Hh Hnext". rewrite (proj1 (class_footprint c)).
    destruct (class_ascii c); indexed_jump; wps_bind.
    - iApply (wp_cast_int _ _ (i2v 40 i64) 40); [done|done|]. iNext.
      iApply (wps_set_integer _ _ _ 40 with "Hh Hnext"). done.
    - iApply (wp_cast_int _ _ (i2v 56 i64) 56); [done|done|]. iNext.
      iApply (wps_set_integer _ _ _ 56 with "Hh Hnext"). done.
  Qed.

  Lemma wps_um_measure e s p n c P Φ :
    um_observe e p c P -∗ um_saved s p n -∗ P -∗
    (um_args s p n -∗ um_pointers s -∗ um_bytes s ↦|it_layout i64| -∗
      allocation_fields (um_header s) (um_width s) c -∗ P -∗
      WPs Goto "#2" {{ um_blocks e s, um_post s Φ }}) -∗
    WPs Goto "#1" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "[#Hkind #Hascii] ([Hp Hn] & Hptrs & Hbytes & Hhead & Hw) HP Hnext".
    iPoseProof (ua_local _ (um_p s) with "Hkind") as "#Hwidth".
    iPoseProof (read_uj_value _ _ (um_p s) with "Hascii") as "#Hflag".
    indexed_jump. wps_bind. iApply wp_operand.
    iApply ("Hwidth" with "[$Hp $HP]"). iIntros (v Hv) "[Hp HP]".
    have Hkind : class_kind c ∈ i64 by destruct c.
    iApply (wp_integer_cast _ _ _ _ _ Hv Hkind). iIntros (k Hk).
    iApply (wps_set_integer _ _ _ _ _ _ _ Hk with "Hw"). iIntros "Hw".
    wps_bind. iApply ("Hflag" with "[$Hp $HP]"). iIntros (w Hw) "[Hp HP]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hw).
    iAssert (integer_field (um_header s) i64 (class_header c) -∗
      WPs Goto "#2" {{ um_blocks e s, um_post s Φ }})%I with "[-Hhead]" as "Hnext".
    { iIntros "Hhead". by iApply ("Hnext" with "[$Hp $Hn] Hptrs Hbytes [$Hhead $Hw] HP"). }
    iPoseProof (wps_um_header e s c Φ with "Hhead Hnext") as "Htail".
    by destruct (class_ascii c).
  Qed.
End Measure.
