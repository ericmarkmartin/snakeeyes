From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import Probe FeatureSizes UnicodeJoinFrame UnicodeJoinGuard
  UnicodeJoinProbe UnicodeAppendChoice UnicodeAppendWidths.

Local Open Scope Z_scope.

Definition ua_decision (edit exact : bool) (c d : Z) (x y : bool) :=
  edit && exact && bool_decide (d ≤ c) && negb (x && negb y).

Section Tests.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (edit exact x y : bool).

  Lemma ua_read_edit e s p q P edit :
    reads_flag P (call_ptr (ua_modifiable e) p) edit -∗
    reads_flag (uj_args s p q ∗ P) (ua_local_call (ua_modifiable e) (uj_left s)) edit.
  Proof.
    iIntros "#Hedit".
    iPoseProof (ua_local _ (uj_left s) p P i32 (bool_to_Z edit) with "Hedit") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> [[$ Hb] $] [Ha HP]". by iFrame.
  Qed.

  Lemma ua_read_exact e s p q P exact :
    reads_flag P (call_pair (ua_exact e) q (ua_type e)) exact -∗
    reads_flag (uj_args s p q ∗ P) (uj_exact (ua_exact e) (ua_type e) (uj_right s)) exact.
  Proof.
    iIntros "#Hexact".
    iPoseProof (read_uj_exact _ _ (uj_right s) with "Hexact") as "#Hread".
    iApply (flag_access with "[] Hread").
    iIntros "!> [[Ha $] $] [Hb HP]". by iFrame.
  Qed.

  (* Each later probe is needed only if every prior probe succeeded.
     A Latin-1 right operand fits the width of an ASCII left one
     but needs a different header and therefore a new allocation. *)
  Lemma ua_from_checks e p q P edit exact c d x y :
    reads_flag P (call_ptr (ua_modifiable e) p) edit -∗
    (□ (⌜edit = true⌝ -∗ reads_flag P (call_pair (ua_exact e) q (ua_type e)) exact)) -∗
    (□ (⌜edit && exact = true⌝ -∗
      uj_value P (call_ptr (ua_kind e) p) i32 c ∗ uj_value P (call_ptr (ua_kind e) q) i32 d)) -∗
    (□ (⌜edit && exact && bool_decide (d ≤ c) = true⌝ -∗
      uj_value P (call_ptr (ua_ascii e) p) u32 (bool_to_Z x) ∗
      □ (⌜x = true⌝ -∗ uj_value P (call_ptr (ua_ascii e) q) u32 (bool_to_Z y)))) -∗
    ua_can_extend e p q P (ua_decision edit exact c d x y).
  Proof.
    iIntros "#Hedit #Hexact #Hwidth #Hascii !>" (s).
    rewrite /ua_decision /ua_grow_test. iApply (flag_and with "[] []").
    - iApply (flag_and with "[] []").
      + iApply (flag_and with "[] []"); first by iApply (ua_read_edit with "Hedit").
        iIntros "!> H". by iApply (ua_read_exact with "(Hexact H)").
      + iIntros "!> H". iDestruct ("Hwidth" with "H") as "[Hl Hr]".
        by iApply (ua_read_width with "Hl Hr").
    - iIntros "!> H". iDestruct ("Hascii" with "H") as "[Hl Hr]".
      iApply flag_negate. by iApply (ua_read_ascii with "Hl Hr").
  Qed.

  Lemma ua_no_change e p q P :
    reads_flag P (call_ptr (ua_modifiable e) p) false -∗ ua_can_extend e p q P false.
  Proof.
    iIntros "#Hedit".
    iApply (ua_from_checks _ _ _ _ false false 1 1 false false with "Hedit [] [] []");
      by iIntros "!> %".
  Qed.
End Tests.
