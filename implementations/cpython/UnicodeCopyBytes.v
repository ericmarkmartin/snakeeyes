From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell MemCopyModel
  UnicodeCopyFrame UnicodeCopyRegisters UnicodeCopyScale.

Local Open Scope Z_scope.

Definition cc_at (base : loc) (width i : Z) := base +ₗ (width * i).
Definition cc_memcpy_call e s :=
  Call (Val (cc_memcpy e))
    [cc_offset (cc_to_data s) (cc_to_kind s) (cc_i s);
     cc_offset (cc_from_data s) (cc_from_kind s) (cc_j s);
     cc_amount (cc_to_kind s) (cc_n s)].

Section Bytes.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Definition cc_saved s dst i src j n width x y :=
    (cc_args_at s dst i src j n 0 ∗
      cc_side_at (cc_from_kind s) (cc_from_data s) width y ∗
      cc_side_at (cc_to_kind s) (cc_to_data s) width x)%I.

  Definition cc_span e x i y j width n R :=
    (∃ q (bytes old : val),
      ⌜(width * i ∈ i64 ∧ width * j ∈ i64 ∧ width * n ∈ i64 ∧ width * n ∈ u64 ∧
        Z.of_nat (length bytes) = width * n ∧ length old = length bytes)%Z⌝ ∗
      fntbl_entry (cc_memcpy e) memcpy_body ∗
      cc_at x width i ↦ old ∗ cc_at y width j ↦{q} bytes ∗
      (cc_at x width i ↦ bytes -∗ cc_at y width j ↦{q} bytes -∗ R))%I.

  Lemma cc_saved_close s dst i src j n width x y :
    cc_saved s dst i src j n width x y -∗ cc_closed s ∗ cc_registers s.
  Proof.
    iIntros "(Hargs & Hfrom & Hto)".
    iSplitL "Hargs"; first by iApply (close_cc_args with "Hargs").
    iSplitL "Hfrom"; by iApply cc_side_release.
  Qed.

  Lemma wp_cc_memcpy e s dst i src j n width x y R :
    cc_saved s dst i src j n width x y -∗ cc_span e x i y j width n R -∗
    WP cc_memcpy_call e s {{ _, cc_saved s dst i src j n width x y ∗ R }}.
  Proof.
    iIntros "((Hd & Hi & Hs & Hj & Hn & Hflag) & (Hfy & Hy) & Htx & Hx) Hspan".
    iDestruct "Hspan" as (q bytes old (Hi & Hj & Hn & Hu & Hbytes & Hlen))
      "(Hcopy & Hold & Hbytes & Hnext)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Hdst".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hsrc".
    rewrite /cc_memcpy_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_cc_offset _ _ _ _ _ _ _ Hi with "Hdst Hx Htx Hi"). iIntros "Hx Htx Hi".
    iApply (wp_cc_offset _ _ _ _ _ _ _ Hj with "Hsrc Hy Hfy Hj"). iIntros "Hy Hfy Hj".
    iApply (wp_cc_amount _ _ _ _ _ Hn Hu with "Htx Hn"). iIntros (v Hv) "Htx Hn".
    rewrite -Hbytes in Hv.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hlen Hv with "Hcopy Hold Hbytes") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hdstbytes & Hbytes)".
    iSplitL "Hd Hi Hs Hj Hn Hflag Hfy Hy Htx Hx"; first by iFrame.
    by iApply ("Hnext" with "Hdstbytes Hbytes").
  Qed.
End Bytes.
