From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch Unary.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen
  BytesNewRow BytesNewAmount BytesNewFrame BytesReallocFrame BytesReallocGuard.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Request.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* _PyBytes_Resize performs the addition in size_t. The signed input
     plus 33 always fits, even if the resulting request exceeds
     PY_SSIZE_T_MAX. In that case PyObject_Realloc rejects it. *)
  Lemma wp_br_amount a n Φ :
    integer_field a i64 (Z.of_nat n) -∗
    (∀ v, ⌜val_to_Z v u64 = Some (Z.of_nat (bytes_extent n))⌝ -∗
      integer_field a i64 (Z.of_nat n) -∗ Φ v) -∗
    WP bytes_amount a {{ Φ }}.
  Proof.
    iIntros "Ha Hnext". rewrite /bytes_amount /bytes_extent_expr bytes_extent_Z.
    iAssert (⌜(33 + Z.of_nat n)%Z ∈ u64⌝)%I as %Hrange.
    { iDestruct "Ha" as "(_ & %x & %Hx & _)".
      have Hsize := val_to_Z_in_range _ _ _ Hx.
      change (-2^63 ≤ Z.of_nat n ≤ 2^63-1) in Hsize.
      iPureIntro. change (0 ≤ 33 + Z.of_nat n ≤ 2^64-1). lia. }
    iApply wp_left_operand. iApply wp_bytes_overhead. iIntros (v Hv).
    iApply wp_right_operand. iApply (wp_bytes_unsigned with "Ha"). iIntros (u Hu) "Ha".
    iApply (wp_int_arithop _ _ _ _ 33 (Z.of_nat n) (33 + Z.of_nat n)); [done|done|done|done|].
    iIntros (z Hz). iNext. iApply ("Hnext" with "[] Ha"). by rewrite (val_to_of_Z _ _ _ _ Hz).
  Qed.

  Definition br_nomem e Φ :=
    (WP Call (Val (bn_oom (br_new e))) [] {{ _, Φ (i2v (-1) i32) }})%I.

  (* Failure of realloc leaves the old block valid. The wrapper frees
     it and only then reports MemoryError, with the result slot already
     set to the returned null pointer. *)
  Lemma wps_br_free e s pv n p old Φ :
    br_saved s pv n p old -∗ WP call_ptr (br_free e) p {{ _, br_nomem e Φ }} -∗
    WPs Goto "#10" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "(Hab & Hv & Ho & Ht) Hfree". br_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply (read_cursor with "Hv"). iIntros "Hv".
    iApply (wp_wand with "Hfree"). iIntros (r) "Hoom".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_wand with "Hoom"). iIntros (v) "Hout".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply wps_return. by iApply (br_saved_done s pv n p old with "[$Hab $Hv $Ho $Ht] Hout").
  Qed.
End Request.
