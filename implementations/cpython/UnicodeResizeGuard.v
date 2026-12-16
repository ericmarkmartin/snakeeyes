From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Probe IndexBounds
  UnicodeJoinFrame UnicodeJoinGuard UnicodeAppendGuard UnicodeResizeCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record ur_symbols := URSymbols {
  ur_common : uj_symbols;
  ur_file : loc; ur_bad : loc; ur_worker : loc;
  ur_modifiable : loc; ur_is_compact : loc; ur_dec : loc;
  ur_copy : loc; ur_compact : loc; ur_inplace : loc
}.

Definition ur_body e :=
  impl_PyUnicode_Resize (ur_file e) (uj_feature (ur_common e)) (uj_type (ur_common e))
    (ur_bad e) (ur_worker e).
Definition ur_worker_body e :=
  impl_unicode_resize (uj_length (ur_common e)) (ur_is_compact e) (ur_dec e)
    (ur_compact e) (ur_copy e) (ur_inplace e) (uj_empty (ur_common e)) (ur_modifiable e).
Definition ur_copy_body u := impl_resize_copy (uj_length u) (uj_max u) (uj_new u) (uj_copy u).

Definition ur_invalid u a b :=
  (((ua_null a) ||{IntOp i32, IntOp i32, i32} (uj_missing u a))
    ||{IntOp i32, IntOp i32, i32} (negative_index b))%E.
Definition ur_rejected (p : loc) (ok : bool) (n : Z) :=
  bool_decide (p = NULL_loc) || negb ok || bool_decide (n < 0).

Section Check.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Definition ur_checked u p P ok :=
    (ua_testable p ∗ □ (⌜p ≠ NULL_loc⌝ -∗ uj_check u p P ok))%I.

  Lemma read_ur_invalid u a b p P ok n :
    ur_checked u p P ok -∗
    reads_flag (pointer_word a p ∗ integer_field b i64 n ∗ P)
      (ur_invalid u a b) (ur_rejected p ok n).
  Proof.
    iIntros "[Htest #Hcheck]". rewrite /ur_rejected /ur_invalid.
    iApply (flag_or_guarded with "[Htest] []").
    - iApply (flag_or_guarded with "[Htest] []").
      + iApply (flag_access _ (pointer_word a p) with "[] [Htest]").
        { iIntros "!> [$ Hrest] Ha". by iFrame. }
        by iApply read_ua_null.
      + iIntros "!> %Hok". apply bool_decide_eq_false_1 in Hok.
        iPoseProof ("Hcheck" $! Hok a) as "#Hread".
        iApply (flag_access with "[] Hread"). iIntros "!> ($ & Hb & $) [Ha HP]". by iFrame.
    - iIntros "!> _". iIntros "!>" (Φ) "(Ha & (%Hb & %v & %Hv & Hb) & HP) Hnext".
      iApply (read_negative_index _ _ _ Hb Hv with "Hb"). iIntros (r Hr) "Hb".
      iApply ("Hnext" with "[] [$Ha Hb $HP]"); first done.
      iSplit; first done. iExists v. by iFrame.
  Qed.
End Check.
