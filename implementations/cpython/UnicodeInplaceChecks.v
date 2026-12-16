From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import CharKind UnicodeFlags UnicodeUnit UnicodeMoveFrame
  UnicodeCacheCompare UnicodeCacheCheck
  UnicodeInplaceMath UnicodeInplaceStart UnicodeInplace UnicodeInplaceFields
  UnicodeInplaceLive UnicodeInplaceProbe UnicodeInplaceTests UnicodeInplaceFlush.
Require SnakeEyes.CPython.UnicodeCharCode.

Local Open Scope Z_scope.

Section Checks.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma uin_checks e links p n bits width old d raw cache Φ :
    flag_bit bits 5 = 0 -> kind_bits bits = unit_kind width -> length raw ≠ 0%nat ->
    fntbl_entry (um_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    uin_probes e links d -∗ uin_flush_entries token e cache -∗
    uin_header token p bits old d raw cache -∗
    (if decide (n > uin_limit width) then
       uin_header token p bits old d raw cache -∗ uin_failure e Φ
     else uin_header token p bits old d raw (uin_clean cache) -∗
       uin_allocate e p n d width (uin_shared cache) Φ) -∗
    uin_resize e p n Φ.
  Proof.
    iIntros (Hcompact Hkind Hraw) "Hkind Hprobes Hfree (Hlen & Hslot & Hfields) Hnext".
    iAssert (⌜cache_shared (uin_cache_ptr d cache) d = uin_shared cache ∧
      cache_separate false (uin_cache_ptr d cache) d = uin_separate cache⌝)%I
      as %[Hshared Hseparate].
    { iApply (uin_tests with "Hfields"). }
    iPoseProof (uin_probe_tests token _ _ p _ old d _ cache Hcompact Hraw
      with "Hprobes") as "[Hshare Hhas]".
    iEval (rewrite Hshared) in "Hshare".
    iEval (rewrite Hseparate) in "Hhas".
    iExists (uin_fields token p bits old d raw cache), d, width, (uin_shared cache).
    iSplitL "Hkind".
    { rewrite -Hkind. iApply (uin_kind with "[] Hkind"). iApply uin_state. }
    iFrame "Hshare Hslot Hfields". iIntros "Hslot Hfields".
    destruct (decide (n > uin_limit width)).
    - by iApply ("Hnext" with "[$Hlen $Hslot $Hfields]").
    - iApply (uin_flush with "Hhas Hfree [$Hslot $Hfields]").
      iIntros "Hrow". by iApply ("Hnext" with "[$Hlen $Hrow]").
  Qed.
End Checks.
