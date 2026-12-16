From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import MemoryGC UnicodeState UnicodeData UnicodeCacheEmpty
  Probe UnicodeFlags UnicodeMoveFrame UnicodeCacheCompare UnicodeCacheCheck UnicodeInplaceFields UnicodeInplaceLive
  UnicodeInplaceRead UnicodeInplaceProbe.
Require SnakeEyes.CPython.UnicodeMoveCode.

Local Open Scope Z_scope.

Section Tests.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The destructor only queries separate ownership. It does not
     require the implementation of the sharing test. *)
  Lemma uin_probe_from e links p bits n d raw cache state ticket :
    flag_bit bits 5 = 0 -> length raw ≠ 0%nat ->
    state_access p bits state -∗ data_entries (um_data e) links (IndirectData d) -∗
    um_cache_entries e -∗
    (fntbl_entry (um_share e)
        (UnicodeMoveCode.impl__PyUnicode_SHARE_UTF8 (um_data e) (um_cache e)) -∗
      reads_flag (uin_view token p n d raw cache state ticket) (call_ptr (um_share e) p)
        (cache_shared (uin_cache_ptr d cache) d)) ∗
    reads_flag (uin_view token p n d raw cache state ticket) (call_ptr (um_has e) p)
      (cache_separate false (uin_cache_ptr d cache) d).
  Proof.
    iIntros (Hcompact Hraw) "#Haccess #Hdata (#Hinline & #Hhas & #Hget)".
    iPoseProof (uin_storage_state token p bits n d raw cache state ticket with "Haccess") as "#Hstate".
    iPoseProof (read_uin_data _ _ _ _ _ _ Hcompact with "Hdata Hstate") as "#Hread".
    iPoseProof (uin_cache_read_from token _ p n d raw cache state ticket with "Hget") as "#Hcache".
    iPoseProof (uin_data_valid_from token p n d raw cache state ticket Hraw) as "#Hd".
    iPoseProof (uin_cache_valid_from token p n d raw cache state ticket Hraw) as "#Hk".
    iSplit.
    - iIntros "Hshare". by iApply (read__PyUnicode_SHARE_UTF8 with "Hshare Hcache Hread Hk Hd").
    - iApply (read__PyUnicode_HAS_UTF8_MEMORY with "Hhas []"). iSplit.
      + by iApply (uin_inline_from _ _ _ _ _ _ _ _ _ _ Hcompact with "Haccess Hinline").
      + iIntros "!> _". iFrame "Hcache". iIntros "!> %Hlive".
        iFrame "Hd Hread". by iApply "Hk".
  Qed.

  (* The share test always reads the cache and data pointers. The
     separate test can skip the latter on an empty cache. Both
     borrow the same fields that commit will eventually overwrite. *)
  Lemma uin_probe_tests e links p bits n d raw cache :
    flag_bit bits 5 = 0 -> length raw ≠ 0%nat ->
    uin_probes e links d -∗
    reads_flag (uin_row token p bits n d raw cache) (call_ptr (um_share e) p)
      (cache_shared (uin_cache_ptr d cache) d) ∗
    reads_flag (uin_row token p bits n d raw cache) (call_ptr (um_has e) p)
      (cache_separate false (uin_cache_ptr d cache) d).
  Proof.
    iIntros (Hcompact Hraw) "(Hdata & Hprobes & Hshare)".
    iDestruct (uin_probe_from e links p bits n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw)) Hcompact Hraw
      with "[] Hdata Hprobes") as "[Htest $]"; first iApply state_access_byte.
    by iApply "Htest".
  Qed.
End Tests.
