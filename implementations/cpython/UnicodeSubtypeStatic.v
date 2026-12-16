From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import MemoryGC MemoryTable MemoryFrame MemoryApi
  ObjectDropType ObjectRelease LastDispatch UnicodeData UnicodeMoveFrame UnicodeCacheEmpty
  UnicodeDropBinding UnicodeSubtypeLinked UnicodeSubtypeBody UnicodeSubtypeDrop.

Section Static.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A minimal direct subtype has the fixed-size Unicode prefix
     as its entire object, with no leading GC or trailing storage.
     The two auxiliary buffers belong to the memory allocator. *)
  Definition us_owned p c s d cache :=
    (us_tail token p c s d cache ∗ token ObjectDomain p 64%nat)%I.

  Definition us_entries dec e r u obj M mem :=
    (ud_entries token dec e r u obj ∗ um_cache_entries e ∗
      fntbl_entry (um_free e) (memory_body (um_runtime e) MemDomain FreeOp) ∗
      fixed_allocator M (um_runtime e) MemDomain mem ∗ free_callback token MemDomain mem)%I.

  Definition us_direct r d :=
    (□ ∀ p t c s hash cache,
       free_slot t (re_free r) -∗ us_zero p t c s d hash -∗ us_owned p c s d cache -∗
       WP call_ptr (re_slot r) p {{ _, free_slot t (re_free r) }})%I.

  (* Reuse the copy's data accessor and object allocator. The
     object-domain and memory-domain tickets never interchange. *)
  Lemma us_release_api dec e r u obj M mem N links d :
    us_entries dec e r u obj M mem -∗ fixed_allocator N (um_runtime e) ObjectDomain obj -∗
    data_entries (um_data e) links (IndirectData d) -∗
    last_dispatch dec (um_runtime e) r ∗ us_direct r d.
  Proof.
    iIntros "((Hdec & Hguard & Hdrop & #Hget & #Hfn & Hfree & Hcallback) &
      #Hcache & Hmem & Hmemtable & Hmemcb) Htable #Hdata".
    iPoseProof (wp_free_api with "Hmem Hmemtable Hmemcb") as "#Hdispose".
    iPoseProof (wp_free_api with "Hfree Htable Hcallback") as "#Halloc".
    iFrame "Hdec Hguard Hdrop Hget".
    iIntros "!>" (p t c s hash cache) "Hslot Hzero [Htail Hticket]".
    iApply (wp_unicode_dealloc_subtype token e r u links p t c s d hash cache _
      with "Hfn Hget Hcache Hdata Hdispose Hslot Hzero Htail").
    iIntros "Hslot %Hp (%raw & %Hsize & Hraw)".
    iAssert (owned_block (aligned_ticket token) ObjectDomain p raw)
      with "[Hticket Hraw]" as "Hblock".
    { rewrite /owned_block /aligned_ticket Hsize. by iFrame. }
    iPoseProof (wp_free_block with "Halloc Hblock") as "Hcall".
    iApply (wp_wand with "Hcall"). by iIntros (v) "_".
  Qed.
End Static.
