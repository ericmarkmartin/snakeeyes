From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.
From SnakeEyes.CAPI Require Import StringBuffers.

Local Open Scope Z_scope.

Section Loan.
  Context `{!refinedcG Σ}.

  Lemma bytes_address (k : loc) bs q :
    k ↦{q} terminated bs -∗ ⌜k.2 ≠ 0⌝.
  Proof.
    iIntros "Hdata". iDestruct (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
    change (1 ≤ k.2) in Hlo. iPureIntro. lia.
  Qed.

  (* Keep half the exposed fraction in the restoring continuation.
     Even a caller with a full allocation receives a read-only loan. *)
  Lemma lend_bytes (k : loc) bs q (R : iProp Σ) :
    (q ≤ 1)%Qp ->
    k ↦{q} terminated bs -∗ (k ↦{q} terminated bs -∗ R) -∗
    read_loan k (byte_val <$> bs) (val_of_loc k) R.
  Proof.
    iIntros (Hq) "Hdata Hclose". iDestruct (bytes_address with "Hdata") as %Hk.
    iDestruct "Hdata" as "[Hdata Hrest]".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iExists k, bs, (q / 2)%Qp. iSplit.
    { iPureIntro. split; first apply val_to_of_loc. split; first done.
      split; last done. eapply Qp.lt_le_trans; last exact Hq.
      apply Qp.lt_sum. exists (q / 2)%Qp. by rewrite Qp.div_2. }
    iFrame "Hdata". iIntros "Hdata". iApply "Hclose". iSplitL "Hdata"; done.
  Qed.
End Loan.
