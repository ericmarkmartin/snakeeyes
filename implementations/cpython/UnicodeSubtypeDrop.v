From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import BufferStorage ObjectRelease ObjectDropType UnicodeData
  UnicodeMoveFrame UnicodeCacheEmpty UnicodeDropFrame UnicodeIndirectDrop
  UnicodeSubtypeSource UnicodeSubtypeLinked UnicodeSubtypeBody UnicodeSubtypeBlank.
Require SnakeEyes.CPython.UnicodeDropCode.

Local Open Scope Z_scope.

Section Destructor.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* This is the Unicode base destructor. A subtype can use it as
     its own slot, or call it after its additional cleanup is done.
     tp_free takes back all 64 bytes and may also require a GC or
     subtype-specific prefix and a larger allocation ticket. *)
  Theorem wp_unicode_dealloc_subtype e r u links p t c s d hash cache (Q : iProp Σ) :
    fntbl_entry (re_slot r) (ud_body e r u) -∗
    fntbl_entry (re_type r) UnicodeDropCode.impl_Py_TYPE -∗
    um_cache_entries e -∗ data_entries (um_data e) links (IndirectData d) -∗
    free_api token MemDomain (um_free e) -∗ free_slot t (re_free r) -∗
    us_zero p t c s d hash -∗ us_tail token p c s d cache -∗
    (free_slot t (re_free r) -∗ ⌜has_layout_loc p void*⌝ -∗ byte_block p 64 -∗
      WP call_ptr (re_free r) p {{ _, Q }}) -∗
    WP call_ptr (re_slot r) p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hget Hentries Hdata Hfree Hslot
      (Hcount & Htype & Hhash & _ & Hview & Hlen & Hbytes) Htail Hnext".
    iDestruct (us_join with "Hview Hbytes Htail") as "[Hpad Hrow]".
    iApply (wp_unicode_dealloc_indirect token e r u links p t (us_bits c) (character_count s) d
      (us_raw c s) cache (us_state p c) Q with
      "Hfn Hget Hentries Hdata Hfree [] Hrow Htype Hslot");
      [by destruct c|by destruct c|by destruct c|apply us_nonempty|iApply us_state_access|].
    iIntros "Htype Hslot Hshell".
    iDestruct (us_reclaim with "Htype Hcount Hlen Hhash Hpad Hshell") as "[Hp Hraw]".
    by iApply ("Hnext" with "Hslot Hp Hraw").
  Qed.
End Destructor.
