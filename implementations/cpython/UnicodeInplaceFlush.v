From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Probe UnicodeMoveFrame UnicodeMoveCache UnicodeCacheSet
  UnicodeInplaceFields UnicodeInplacePurge.
Require SnakeEyes.CPython.UTF8ViewCode.

Section Flush.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : iProp Σ).

  Definition uin_flush_entries e cache : iProp Σ :=
    (if uin_separate cache then
      fntbl_entry (um_cache e) UTF8ViewCode.impl__PyUnicode_UTF8 ∗
      free_api token MemDomain (um_free e) ∗ um_setters e
    else emp)%I.

  (* On every path reaching realloc, a separate cache has already
     been released. A cache sharing the data was left untouched. *)
  Lemma uin_flush e p bits n d raw cache R :
    reads_flag (uin_row token p bits n d raw cache)
      (call_ptr (um_has e) p) (uin_separate cache) -∗
    uin_flush_entries e cache -∗ uin_row token p bits n d raw cache -∗
    (uin_row token p bits n d raw (uin_clean cache) -∗ R) -∗
    uin_prepare e p (uin_shared cache) R.
  Proof.
    iIntros "Hhas Hentries Hrow Hnext".
    rewrite /uin_prepare. destruct (uin_shared cache) eqn:Hshared.
    { have -> : uin_clean cache = cache by destruct cache.
      by iApply "Hnext". }
    iExists (uin_row token p bits n d raw cache), (uin_separate cache).
    iFrame "Hhas Hrow". iIntros "Hrow".
    destruct cache as [| |k size bytes]; try by iApply "Hnext".
    iDestruct "Hentries" as "(Hget & Hfree & Hset)".
    iDestruct "Hrow" as "(Hslot & Hstate & Hview & Hdata & _ & Hside)".
    iApply (um_flush_separate with "Hget Hfree Hset Hside Hview").
    iIntros "Hview". iApply "Hnext". rewrite /uin_row /uin_fields /=. by iFrame.
  Qed.
End Flush.
