From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Probe UnicodeFlags UnicodeMoveFrame
  UnicodeCacheCompare UnicodeCacheCheck UnicodeInplaceFields UnicodeInplaceLive
  UnicodeInplaceRead UnicodeInplaceProbe.

Local Open Scope Z_scope.

Section Tests.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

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
    iIntros (Hcompact Hraw) "(#Hdata & (#Hinline & #Hhas & #Hget) & #Hshare)".
    iPoseProof (uin_state token p bits n d raw cache) as "#Hstate".
    iPoseProof (read_uin_data _ _ _ _ _ _ Hcompact with "Hdata Hstate") as "#Hread".
    iPoseProof (uin_cache_read token _ p bits n d raw cache with "Hget") as "#Hcache".
    iPoseProof (uin_data_valid token p bits n d raw cache Hraw) as "#Hd".
    iPoseProof (uin_cache_valid token p bits n d raw cache Hraw) as "#Hk".
    iSplit.
    - by iApply (read__PyUnicode_SHARE_UTF8 with "Hshare Hcache Hread Hk Hd").
    - iApply (read__PyUnicode_HAS_UTF8_MEMORY with "Hhas []"). iSplit.
      + by iApply (uin_inline _ _ _ _ _ _ _ _ Hcompact with "Hinline").
      + iIntros "!> _". iFrame "Hcache". iIntros "!> %Hlive".
        iFrame "Hd Hread". by iApply "Hk".
  Qed.
End Tests.
