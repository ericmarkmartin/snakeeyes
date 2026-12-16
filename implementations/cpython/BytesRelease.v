From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Unary Memory.
From SnakeEyes.CPython Require Import Immortal Increment CountWord IntegerCell MemoryGC
  GCHeader GCReference InitVar ObjectBlank ObjectRelease BufferStorage BytesNewFrame
  BytesNewRow BytesWriter BytesGrowth.

Local Open Scope Z_scope.

Section Bytes.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma bytes_reclaim d p n :
    bytes_private token d p n -∗
    type_word p (bn_type d) ∗ low_count p 1 ∗ upper_half p ∗
    (full_count p 0 1 -∗ type_word p (bn_type d) -∗ bytes_raw token p n).
  Proof.
    iIntros "[(Hticket & (Htype & Hlo & Hhi & Hsize) & Hhash & Hend) Hroom]".
    iFrame "Htype Hlo Hhi". iIntros "Hzero Htype".
    iPoseProof (close_variable_header with "Hzero Htype Hsize") as "Hheader".
    iPoseProof (forget_integer with "Hhash") as "Hhash".
    iAssert (bytes_blank token p n) with "[-]" as "Hblank".
    { iFrame. iSplit; first done. iPureIntro. by apply has_layout_loc_1. }
    iEval (rewrite -split_raw_bytes) in "Hblank". by iDestruct "Hblank" as "[_ $]".
  Qed.

  (* The release of this private object never touches the class count.
     PyBytes_Type is expected to have the base destructor and object
     allocator's free slot in the realized table. *)
  Theorem wp_release_private_bytes api e d p n :
    release_services (aligned_ticket token) api (bn_runtime d) e -∗
    release_fields (bn_runtime d) e (bn_type d) -∗ bytes_private token d p n -∗
    WP call_ptr api p {{ _, release_fields (bn_runtime d) e (bn_type d) }}.
  Proof.
    iIntros "Hrelease Hfields Hprivate".
    iDestruct (bytes_reclaim with "Hprivate") as "(Hword & Hlo & Hhi & Hjoin)".
    iApply (wp_release_block with "Hrelease Hfields Hword Hlo Hhi").
    iIntros "Hzero Hword". iDestruct ("Hjoin" with "Hzero Hword") as (raw Hlen) "Hblock".
    by iExists raw.
  Qed.

  Lemma writer_release_bytes w e d n refs (R : iProp Σ) :
    release_services (aligned_ticket token) (we_dec w) (bn_runtime d) e -∗
    release_fields (bn_runtime d) e (bn_type d) -∗
    (low_count (bn_type d) (incremented refs) -∗
      release_fields (bn_runtime d) e (bn_type d) -∗ R) -∗
    bytes_release token w d n refs R.
  Proof.
    iIntros "Hrelease Hfields Hnext". iIntros (p) "Hprivate Hclass".
    iPoseProof (wp_release_private_bytes with "Hrelease Hfields Hprivate") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hfields". by iApply ("Hnext" with "Hclass Hfields").
  Qed.
End Bytes.
