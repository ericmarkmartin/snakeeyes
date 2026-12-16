From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import MemoryTable MemoryFrame MemoryApi MemoryGC
  UnicodeMoveFrame UnicodeCacheSet UnicodeInplaceFields UnicodeInplaceProbe
  UnicodeInplaceFlush UnicodeInplacePublish UnicodeInplacePhysical.

Section Bind.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uin_free e rt N tbl :=
    (fntbl_entry (um_free e) (memory_body rt MemDomain FreeOp) ∗
     fixed_allocator N rt MemDomain tbl ∗
     free_callback token MemDomain tbl ∗ um_setters e)%I.

  Definition uin_bindings e rt links d cache N obj M mem :=
    (uin_probes e links d ∗ uin_writes e cache ∗
     fntbl_entry (um_realloc e) (memory_body rt ObjectDomain ReallocOp) ∗
     fixed_allocator N rt ObjectDomain obj ∗
     realloc_callback (aligned_ticket token) ObjectDomain obj ∗
     (if uin_separate cache then uin_free e rt M mem else emp))%I.

  (* The two independently pinned tables correspond to the domain
     selected by each extracted CPython allocator entry point. *)
  Lemma uin_bind e rt links d cache N obj M mem :
    uin_bindings e rt links d cache N obj M mem -∗ uin_services token e links d cache.
  Proof.
    iIntros "(#Hprobe & Hwrite & Hfn & Htbl & Hresize & Hfree)".
    iFrame "Hprobe Hwrite".
    iSplitR "Hfn Htbl Hresize"; last by iApply (wp_realloc_api with "Hfn Htbl Hresize").
    rewrite /uin_flush_entries. destruct (uin_separate cache); last done.
    iDestruct "Hprobe" as "(_ & (_ & _ & Hget) & _)".
    iDestruct "Hfree" as "(Hfn & Htbl & Hdrop & Hset)". iFrame "Hget Hset".
    by iApply (wp_free_api with "Hfn Htbl Hdrop").
  Qed.
End Bind.
