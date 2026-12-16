From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import GCHeader ObjectDropType ObjectRelease UnicodeData
  UnicodeState UnicodeFlags UnicodeWriteChecks UnicodeMoveFrame UnicodeCacheCheck UnicodeCacheEmpty
  UnicodeDropFrame UnicodeDropGeneric UnicodeInplaceFields UnicodeInplaceLive
  UnicodeInplaceProbe UnicodeInplaceTests UnicodeIndirectBlock.
Require SnakeEyes.CPython.UnicodeDropCode.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A noncompact subtype stores its data in the memory domain.
     The cache may be absent, shared with that data or backed by
     a separate allocation in the same domain. *)
  Theorem wp_unicode_dealloc_indirect e r u links p t bits n d raw cache state (Q : iProp Σ) :
    flag_bit bits 7 = 0 -> interned_bits bits = 0 -> flag_bit bits 5 = 0 ->
    length raw ≠ 0%nat ->
    fntbl_entry (re_slot r) (ud_body e r u) -∗
    fntbl_entry (re_type r) UnicodeDropCode.impl_Py_TYPE -∗
    um_cache_entries e -∗ data_entries (um_data e) links (IndirectData d) -∗
    free_api token MemDomain (um_free e) -∗ state_access p bits state -∗
    ud_indirect_live token p n d raw cache state -∗ type_word p t -∗ free_slot t (re_free r) -∗
    (type_word p t -∗ free_slot t (re_free r) -∗ ud_indirect_shell p n d cache state -∗
      WP call_ptr (re_free r) p {{ _, Q }}) -∗
    WP call_ptr (re_slot r) p {{ _, Q }}.
  Proof.
    iIntros (Hstatic Hi Hc Hraw)
      "Hfn Hget #Hentries Hdata #Hfree #Haccess Hrow Htype Hslot Hnext".
    iPoseProof "Hentries" as "((_ & _ & #Hcompact) & _ & #Hview)".
    set ticket := token MemDomain d (length raw).
    iPoseProof (uin_probe_from token e links p bits n d raw cache state ticket Hc Hraw
      with "Haccess Hdata Hentries") as "[_ #Htest]".
    iAssert (⌜cache_separate false (uin_cache_ptr d cache) d = uin_separate cache⌝)%I as %Hsep.
    { iDestruct "Hrow" as "[_ Hfields]".
      by iDestruct (uin_tests_from with "Hfields") as %[_ ?]. }
    iEval (rewrite Hsep) in "Htest".
    iApply (wp_unicode_dealloc_from e r u p t bits false (uin_separate cache)
      (ud_indirect_live token p n d raw cache state)
      (ud_indirect_data token p n d raw cache state)
      (ud_indirect_shell p n d cache state) _ _ Hstatic Hi Hc with
      "Hfn Hcompact [] Htest [] [Hget] Hrow Htype Hslot [] [] Hnext").
    - by iApply (uin_view_state with "Haccess").
    - by iApply (ud_indirect_state with "Haccess").
    - by iApply wp_Py_TYPE_word.
    - iIntros "Hrow". by iApply (ud_indirect_cache with "Hview Hfree Hrow").
    - iIntros "Hdata". by iApply (ud_indirect_release with "Hfree Hdata").
  Qed.
End Drop.
