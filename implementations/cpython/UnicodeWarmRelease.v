From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Decrement ObjectDrop ObjectRelease MemoryTable
  MemoryFrame MemoryApi UnicodeClass UnicodeData UnicodeNewFrame UnicodeMoveFrame
  UnicodeCacheEmpty UnicodeDropBinding UnicodeWarmFields UnicodeWarmDrop.

Section Release.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition uw_release_entries dec e r u links c N obj M mem :=
    (ud_entries token dec e r u obj ∗ um_cache_entries e ∗
     data_entries (um_data e) links (CompactData (class_ascii c)) ∗
     fixed_allocator N (um_runtime e) ObjectDomain obj ∗
     fntbl_entry (um_free e) (memory_body (um_runtime e) MemDomain FreeOp) ∗
     fixed_allocator M (um_runtime e) MemDomain mem ∗
     free_callback token MemDomain mem)%I.

  (* The decremented reference is the last owner of two allocations.
     Release the cache through PyMem_Free and the compact object
     through its type's PyObject_Free slot. *)
  Theorem wp_uw_release dec e r u links p new c s k bytes N obj M mem :
    uw_release_entries dec e r u links c N obj M mem -∗
    release_fields (um_runtime e) r (nu_type new) -∗ uw_text token new p c s k bytes -∗
    WP call_ptr dec p {{ _, release_fields (um_runtime e) r (nu_type new) }}.
  Proof.
    iIntros "((Hdec & Hguard & Hdrop & #Hget & Hfn & Hfree & Hcallback) &
      Hcache & Hdata & Htable & Hmem & Hmemtable & Hmemcb)
      (Htrace & Hd & Hslot) ([%Ha _] & (Htype & Hlo & Hhi & %Hp & Hticket & Hpad) &
      Hrecord & Hpayload)".
    iPoseProof (wp_free_api with "Hmem Hmemtable Hmemcb") as "#Hdispose".
    iPoseProof (wp_free_api with "Hfree Htable Hcallback") as "#Halloc".
    iPoseProof (last_word with "Hlo Hhi") as "Hone".
    iApply (wp_decrement_mortal with "Hdec Hguard Hone"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hdrop Hget Htype Hd Htrace").
    iIntros "Htype Hd Htrace".
    iPoseProof (wp_unicode_dealloc_warm token e r u links p (nu_type new) c s k bytes Ha
      with "Hfn Hget Hcache Hdata Hdispose Halloc Hslot Htype Hzero
        [$Hticket $Hpad $Hpayload] Hrecord") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "Hslot". by iFrame.
  Qed.
End Release.
