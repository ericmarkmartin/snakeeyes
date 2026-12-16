From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask BufferStorage BytesWriterRow BytesWriterCleanup.

Local Open Scope Z_scope.

Section Output.
  Context `{!refinedcG Σ}.

  Definition writer_filled p n bytes :=
    (⌜(length bytes ≤ n)%nat⌝ ∗ p ↦ scan_bytes bytes ∗
      byte_block (p +ₗ Z.of_nat (length bytes)) (n - length bytes))%I.

  Lemma writer_filled_empty p n :
    byte_block p n -∗ writer_filled p n [].
  Proof.
    iIntros "Hraw". rewrite /writer_filled /= Nat.sub_0_r shift_loc_0.
    iDestruct "Hraw" as (v Hv) "Hv".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hv") as "#Hb".
    iSplit; first by iPureIntro; lia. iSplitR; first by rewrite heap_mapsto_nil.
    iExists v. by iFrame.
  Qed.

  (* Each encoder works only inside its own requested prefix. No
     byte of the unrequested tail or the final padding is lent. *)
  Lemma open_writer_area wr n :
    (n ≤ 512)%nat -> writer_area wr -∗
    byte_block (small_start wr) n ∗
      (∀ bytes, writer_filled (small_start wr) n bytes -∗ writer_output wr bytes).
  Proof.
    iIntros (Hn) "(%raw & %pad & %Hlen & Hraw & Hpad)".
    destruct Hlen as [Hraw Hpad].
    iAssert (byte_block (small_start wr) 512) with "[Hraw]" as "Harea".
    { iExists raw. by iFrame. }
    iEval (rewrite (split_block _ _ n Hn)) in "Harea". iDestruct "Harea" as "[$ Htail]".
    iIntros (bytes) "(%Hsize & Hbytes & Hfree)".
    iFrame "Hbytes". iIntros "Hbytes".
    iAssert (byte_block (small_start wr) 512) with "[Hbytes Htail Hfree]" as "Harea".
    { rewrite (split_block _ _ n Hn) (split_block _ n _ Hsize).
      iFrame "Htail Hfree". iExists (scan_bytes bytes). iFrame "Hbytes".
      by rewrite /scan_bytes length_fmap. }
    iDestruct "Harea" as (data Hdata) "Hdata". iExists data, pad. by iFrame.
  Qed.
End Output.
