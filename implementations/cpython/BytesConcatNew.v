From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import Increment BytesNewFrame BytesNewRow BytesNewMemory
  BytesNewAllocate BytesNewSize BytesNewCopy BytesNewFinish BytesNew BytesGrowth
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease
  BytesConcatFrame BytesConcatOutput BytesConcatAllocate.

Local Open Scope Z_scope.

Section New.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (n m : nat) (Φ : val -> iProp Σ) (Q : iProp Σ).

  Definition bc_lengths s n m Q :=
    (ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗ Q)%I.

  (* Public overflow is checked before allocation. The allocator has a
     second check for the header and the final NUL. In either failure
     case both input descriptor lengths are still available. *)
  Definition bc_new_paths e d s n m refs Φ :=
    bytes_paths d (n + m)
      (low_count (bn_type d) refs -∗
        bc_lengths s n m (ac_done (bc_buffers e) s (Φ (val_of_loc NULL_loc))))
      (∀ p, bytes_record token d p (n + m) -∗ low_count (bn_type d) (incremented refs) -∗
        bc_lengths s n m (bc_fill e s p n m (Φ (val_of_loc p))))%I.

  Theorem bc_request_new e d s n m refs Φ :
    (0 < n + m)%nat -> bytes_constructor token d (ac_from (bc_buffers e)) -∗
    bytes_bounds token (n + m) -∗ low_count (bn_type d) refs -∗
    bc_new_paths e d s n m refs Φ -∗ bc_request e s n m Φ.
  Proof.
    iIntros (Hn) "[Hnew Hsize] Hbound Htype Hpaths". iIntros (v Hv) "Hleft Hright".
    iPoseProof (wp_PyBytes_FromStringAndSize_canonical token d _ NULL_loc 1%Qp v (n + m)%nat
      None refs _ _ Hv Hn ltac:(done) with "Hnew [] Hsize Hbound Htype Hpaths []") as "Hcall";
      [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "(%Hcanonical & _ & Hspace)".
    iDestruct "Hspace" as "[[%Hnull Hfail]|Halloc]".
    - destruct Hcanonical as [u ->]. rewrite val_to_of_loc in Hnull. injection Hnull as ->.
      iLeft. iSplit; first done. iDestruct "Hfail" as "[Hnext Htype]".
      by iApply ("Hnext" with "Htype Hleft Hright").
    - iDestruct "Halloc" as (p [-> _]) "(_ & Hrecord & Hblock & Htype & Hnext)".
      iRight. iExists p. iSplit; first done. iSplit.
      { iDestruct "Hrecord" as "[(_ & #Hb & _) _]". done. }
      iFrame "Hblock". by iApply ("Hnext" with "Hrecord Htype Hleft Hright").
  Qed.
End New.
