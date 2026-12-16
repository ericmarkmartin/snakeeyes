From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import ReleaseCode MemoryGC MemoryTable MemoryFrame MemoryApi
  ObjectRelease UnicodeMoveFrame UnicodeCacheEmpty UnicodeMoveRelease UnicodeDropFrame UnicodeDrop.
Require SnakeEyes.CPython.ObjectDropCode.

Section Binding.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition ud_entries dec e r u tbl :=
    (fntbl_entry dec (impl_Py_DECREF (re_dealloc r) (re_mortal r)) ∗
      fntbl_entry (re_mortal r) impl__Py_IsImmortal ∗
      fntbl_entry (re_dealloc r) (ObjectDropCode.impl__Py_Dealloc (um_runtime e) (re_type r)) ∗
      fntbl_entry (re_type r) ObjectDropCode.impl_Py_TYPE ∗
      fntbl_entry (re_slot r) (ud_body e r u) ∗
      fntbl_entry (re_free r) (memory_body (um_runtime e) ObjectDomain FreeOp) ∗
      free_callback (aligned_ticket token) ObjectDomain tbl)%I.

  (* Reuse the allocator installation from the attempted resize
     and the cache test it ran before reallocation. *)
  Lemma ud_bind dec e r u N tbl p t c s :
    ud_entries dec e r u tbl -∗ um_cache_entries e -∗
    fixed_allocator N (um_runtime e) ObjectDomain tbl -∗
    um_release token dec (um_runtime e) r p t c s.
  Proof.
    iIntros "($ & $ & $ & #Htype & Hfn & Hfree & Hcallback) Hcache Htable".
    iFrame "Htype". iApply (wp_unicode_dealloc with "Hfn Htype Hcache").
    by iApply (wp_free_api with "Hfree Htable Hcallback").
  Qed.
End Binding.
