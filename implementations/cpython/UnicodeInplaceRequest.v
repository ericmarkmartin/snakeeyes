From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import TwoArgs Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeAllocation
  UnicodeMoveRequest UnicodeInplaceFrame UnicodeInplaceStart UnicodeInplacePurge.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Request.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  Definition uin_reallocated s p n r shared :=
    (uin_args s p n ∗ uin_sizes s ∗ integer_field (uin_share s) i32 (bool_to_Z shared) ∗
      pointer_word (uin_data s) r)%I.

  (* The result replaces the data local on both paths. A failed
     realloc does not write to the object's data field. *)
  Lemma wps_uin_request e s p n d size shared K Φ :
    size ∈ size_t ->
    uin_ready s p n d size shared -∗ um_request e d size (uin_failure e Φ) K -∗
    (∀ r, ⌜r ≠ NULL_loc⌝ -∗ uin_reallocated s p n r shared -∗ K r -∗
       WPs Goto "#3" {{ uin_blocks e s, uin_post s Φ }}) -∗
    WPs Goto "#2" {{ uin_blocks e s, uin_post s Φ }}.
  Proof.
    iIntros (Hsize) "(Hargs & Hx & Hw & Hh & Hd) Halloc Hnext".
    indexed_jump. wps_bind.
    iApply (wp_um_realloc _ _ _ _ _ _ _ _ Hsize with "Hd Hx Halloc").
    iIntros (v) "Hd Hx Hspace". iDestruct (forget_word with "Hd") as "Hd".
    iApply (wps_unicode_space with "Hd Hspace"). iSplit.
    - iIntros "Hd Herr". iDestruct (forget_integer with "Hh") as "Hh".
      indexed_jump. by iApply (wps_uin_failure _ _ p n with "[$Hargs $Hx $Hw $Hh $Hd] Herr").
    - iIntros (r [Hnz Hr]) "Hr HK". indexed_jump.
      by iApply ("Hnext" $! r with "[] [$Hargs $Hx $Hw $Hh $Hr] HK").
  Qed.
End Request.
