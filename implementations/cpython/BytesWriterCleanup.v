From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import ASCIIMask IntegerCell UTF8FillFrame UTF8FillBuffer
  UTF8FillResult UTF8FillKnown BytesWriterCode BytesWriterRow BytesWriterDrop.

Local Open Scope Z_scope.

Section Cleanup.
  Context `{!refinedcG Σ}.

  (* In the small-array path the buffer field still has the exact
     all-zero representation created by memset. No reference is lost. *)
  Lemma writer_small_drop e dec wr cap n flag (R : iProp Σ) :
    fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc dec) -∗
    writer_header wr cap n flag -∗ writer_area wr -∗ R -∗ writer_cleanup e wr R.
  Proof.
    iIntros "Hdrop ((%Ha & #Hb & Hptr & Hmisc) & Hcap & Hflag) Harea HR".
    have Hnull : val_to_loc NULL_bytes = Some NULL_loc.
    { rewrite /val_to_loc /val_to_loc_n /NULL_bytes. simpl. by rewrite bool_decide_true. }
    iApply (wp__PyBytesWriter_Dealloc _ _ _ _ _ _ Ha Hnull with "Hdrop Hb [] Hptr").
    - iApply wp_if_precond_null.
    - rewrite /writer_release (bool_decide_false (NULL_loc ≠ NULL_loc)); last naive_solver.
      iIntros "Hptr". iFrame "HR".
      iApply (close_writer wr cap n flag with "[Hmisc Hptr Hcap Hflag] Harea").
      rewrite /writer_header /writer_fixed. by iFrame "∗ Hb".
  Qed.

  Definition writer_output wr bytes :=
    (small_start wr ↦ scan_bytes bytes ∗
      (small_start wr ↦ scan_bytes bytes -∗ writer_area wr))%I.

  (* Preserve the live output while the caller measures and copies it.
     The deallocator regains every byte of the original stack slot. *)
  Lemma prepared_small e dec wr n bytes Err R :
    fntbl_entry (fe_drop e) (impl__PyBytesWriter_Dealloc dec) -∗
    writer_reserved wr n -∗ writer_output wr bytes -∗ R -∗
    prepared_bytes e bytes Err R wr (val_of_loc (writer_end wr WriterSmall bytes)).
  Proof.
    iIntros "Hdrop ((%Ha & #Hb & Hptr & Hmisc) & Hcap & Hflag) [Hbytes Hback] HR".
    iRight. iExists WriterSmall. iSplit; first done. iSplitL "Hflag Hbytes".
    { rewrite /writer_payload /writer_fields. by iFrame "∗ Hb". }
    iIntros "[(_ & Hflag & _) Hbytes]".
    iApply (writer_small_drop _ _ _ 512 n 1 with "Hdrop [Hptr Hmisc Hcap Hflag] (Hback Hbytes) HR").
    rewrite /writer_header /writer_fixed. by iFrame "∗ Hb".
  Qed.
End Cleanup.
