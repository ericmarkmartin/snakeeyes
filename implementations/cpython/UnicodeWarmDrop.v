From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import MemoryGC Immortal GCHeader ObjectDropType ObjectRelease
  UnicodeClass UnicodeData UnicodeRecord UnicodeMoveFrame UnicodeCacheEmpty UnicodeCacheAddress
  UnicodeDropFrame UnicodeDropGeneric UnicodeDropCached UnicodeWarmFields UnicodeWarmRead
  UnicodeWarmTest UnicodeWarmBlank.
Require SnakeEyes.CPython.UnicodeDropCode.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_unicode_dealloc_warm e r u links p t c s k bytes :
    class_ascii c = false ->
    fntbl_entry (re_slot r) (ud_body e r u) -∗
    fntbl_entry (re_type r) UnicodeDropCode.impl_Py_TYPE -∗
    um_cache_entries e -∗ data_entries (um_data e) links (CompactData (class_ascii c)) -∗
    free_api token MemDomain (um_free e) -∗
    free_api (aligned_ticket token) ObjectDomain (re_free r) -∗
    free_slot t (re_free r) -∗ type_word p t -∗ full_count p 0 1 -∗
    uw_shell token p c s -∗ uw_record token p c (character_count s) k bytes -∗
    WP call_ptr (re_slot r) p {{ _, free_slot t (re_free r) }}.
  Proof.
    iIntros (Ha) "Hfn Hget #Hentries Hdata Hcache Halloc Hslot Htype Hcount Hshell Hrecord".
    iPoseProof "Hentries" as "((_ & _ & #Hcompact) & _ & #Hview)".
    iAssert (⌜k ≠ NULL_loc⌝)%I as %Hnz.
    { by iApply (uw_allocated with "Hrecord"). }
    iAssert (⌜k.2 ≠ (new_start p c).2⌝)%I as %Hsep.
    { iDestruct "Hshell" as "(_ & _ & _ & Hpayload)".
      by iApply (uw_distinct with "Hrecord Hpayload"). }
    iPoseProof (read_uw_separate token _ _ _ _ (character_count s) _ bytes Ha Hnz Hsep with
      "Hentries Hdata") as "#Htest".
    set R := uw_stale p c (character_count s) k bytes.
    iApply (wp_unicode_dealloc_from e r u p t (class_state c) true true _ R R _ _ with
      "Hfn Hcompact [] Htest [] [Hget] Hrecord Htype Hslot [Hcache] [] [Hcount Hshell Halloc]").
    - by destruct c.
    - by destruct c.
    - by destruct c.
    - iApply uw_state.
    - iApply uw_stale_state.
    - by iApply wp_Py_TYPE_word.
    - iIntros "(Hflags & Hz & Hfields & Hbytes)".
      iEval (rewrite cache_ticket) in "Hbytes".
      iApply (ud_free_cache with "Hview Hcache Hfields Hbytes").
      iIntros "Hfields". by iFrame.
    - by iIntros "$".
    - iIntros "Htype Hslot Hstale".
      iDestruct (uw_reclaim _ _ _ _ _ _ _ Ha with "Hcount Htype Hshell Hstale")
        as "(%raw & _ & Hblock)".
      iPoseProof (wp_free_block with "Halloc Hblock") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (v) "_".
  Qed.
End Drop.
