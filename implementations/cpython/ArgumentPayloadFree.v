From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import BufferStorage ReserveCells GCHeader Immortal
  MemoryTable MemoryFrame MemoryApi RawMemoryCode RawMemoryBlock RawMemoryApi
  ObjectFixedBlock ArgumentPayloadAccess.

Section Free.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma payload_storage p owner target spare :
    payload_words p owner target spare -∗ byte_block (p +ₗ 16) 24.
  Proof.
    iIntros "(_ & Ho & Ht & Hs)".
    iPoseProof (forget_word with "Ho") as "Ho".
    iPoseProof (forget_word with "Ht") as "Ht".
    iPoseProof (forget_word with "Hs") as "Hs".
    iEval (rewrite block_layout) in "Ho Ht Hs".
    rewrite (split_block _ 24 8 ltac:(lia)) (split_block _ 16 8 ltac:(lia)) !shift_loc_assoc.
    iDestruct "Ho" as "[_ $]". iDestruct "Ht" as "[_ $]". iDestruct "Hs" as "[_ $]".
  Qed.

  Lemma wp_payload_free api p ty owner target spare :
    free_api token ObjectDomain api -∗ token ObjectDomain p 40 -∗
    full_count p 0 1 -∗ type_word p ty -∗ payload_words p owner target spare -∗
    WP call_ptr api p {{ _, emp }}.
  Proof.
    iIntros "Hfree Hticket Hzero Htype Hwords".
    iPoseProof (payload_storage with "Hwords") as "Hbytes".
    iDestruct (close_fixed_object token p ty 24 with "Hticket Hzero Htype Hbytes")
      as (raw) "Hblock".
    by iApply (wp_free_block with "Hfree Hblock").
  Qed.

  (* One concrete specialization of the object allocator dispatch.
     This covers the raw backend selected by PYTHONMALLOC=malloc. *)
  Lemma payload_free_raw N rt tbl api libc :
    fntbl_entry api (memory_body rt ObjectDomain FreeOp) -∗
    fixed_allocator N rt ObjectDomain tbl -∗
    fntbl_entry (mem_free tbl) (impl__PyMem_RawFree libc) -∗
    libc_free token ObjectDomain libc -∗ free_api (raw_ticket token) ObjectDomain api.
  Proof.
    iIntros "Hfree Htable Hraw Hlib".
    iApply (wp_free_api with "Hfree Htable"). by iApply (wp_raw_free with "Hraw Hlib").
  Qed.
End Free.
