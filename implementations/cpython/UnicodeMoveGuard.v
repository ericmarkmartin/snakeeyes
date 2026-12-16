From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeClass UnicodeAllocationMath
  UnicodeMoveFrame UnicodeMoveMeasure GCMalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (P : iProp Σ).

  Definition um_nomemory e R := (WP Call (Val (um_error e)) [] {{ _, R }})%I.

  Definition um_measured s p n c :=
    (um_args s p n ∗ um_pointers s ∗ um_bytes s ↦|it_layout i64| ∗
      allocation_fields (um_header s) (um_width s) c)%I.

  Definition um_sized s p n size :=
    (um_args s p n ∗ um_pointers s ∗ integer_field (um_bytes s) i64 size ∗
      um_header s ↦|it_layout i64| ∗ um_width s ↦|it_layout i64|)%I.

  Lemma um_forget_measure s p n c :
    um_measured s p n c -∗ um_saved s p n.
  Proof.
    iIntros "(Hargs & Hptrs & Hbytes & Hhead & Hw)".
    iDestruct (forget_integer with "Hhead") as "Hhead".
    iDestruct (forget_integer with "Hw") as "Hw". by iFrame.
  Qed.

  Lemma wps_um_limit e s p n c Φ :
    um_measured s p n c -∗
    ((⌜n > allocation_limit c⌝ -∗ um_nomemory e (Φ (val_of_loc NULL_loc))) ∧
     (⌜n ≤ allocation_limit c⌝ -∗ um_measured s p n c -∗
       WPs Goto "#3" {{ um_blocks e s, um_post s Φ }})) -∗
    WPs Goto "#2" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros "([Hp Hn] & Hptrs & Hbytes & Hsize) Hnext".
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn". iApply wp_right_operand.
    iApply (wp_limit_math with "Hsize"). iIntros (limit Hlimit) "Hsize".
    iApply (wp_int_gt _ _ _ n (allocation_limit c)); [done|done|]. iNext.
    case_bool_decide as Hover.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hnext" as "[Hfail _]". indexed_jump. wps_bind.
      iApply (wp_wand with "(Hfail [])"); first done.
      iIntros (z) "Hout". iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
      iApply wps_return.
      iApply (um_finish _ p n with "[-Hout] Hout").
      by iApply (um_forget_measure _ _ _ c with "[$Hp $Hn $Hptrs $Hbytes $Hsize]").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hnext" as "[_ Hnext]". indexed_jump.
      iApply ("Hnext" with "[] [$Hp $Hn $Hptrs $Hbytes $Hsize]"). iPureIntro. lia.
  Qed.

  Lemma wps_um_bytes s p n c tail Q Ψ :
    0 < n -> n ≤ allocation_limit c ->
    um_measured s p n c -∗
    (um_sized s p n (allocation_size c n) -∗ WPs tail {{ Q, Ψ }}) -∗
    WPs (Val (um_bytes s) <-{IntOp i64} allocation_math (um_n s) (um_header s) (um_width s);
      tail) {{ Q, Ψ }}.
  Proof.
    iIntros (Hn Hfit) "([Hp Hn] & Hptrs & Hbytes & Hsize) Hnext". wps_bind.
    iApply (wp_allocation_math _ _ _ _ _ _ Hn Hfit with "Hn Hsize").
    iIntros (v Hv) "Hn [Hhead Hw]".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hbytes"). iIntros "Hbytes".
    iDestruct (forget_integer with "Hhead") as "Hhead".
    iDestruct (forget_integer with "Hw") as "Hw".
    by iApply ("Hnext" with "[$Hp $Hn $Hptrs $Hbytes $Hhead $Hw]").
  Qed.
End Guard.
