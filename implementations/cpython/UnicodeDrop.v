From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Stack Memory.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen MemoryGC ObjectDropType ObjectFreeSlot
  ObjectRelease UnicodeCacheEmpty UnicodeMovePack UnicodeMoveRelease
  UnicodeDropCode UnicodeDropFrame UnicodeDropState UnicodeDropCache.

Local Open Scope string_scope.

Section Destructor.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* No data pointer or allocator side block needs to be submitted
     for a compact object with an empty cache. The type's tp_free
     receives the entire object allocation, including the terminator. *)
  Theorem wp_unicode_dealloc e r u p t c s :
    fntbl_entry (re_slot r) (ud_body e r u) -∗ fntbl_entry (re_type r) impl_Py_TYPE -∗
    um_cache_entries e -∗ free_api (aligned_ticket token) ObjectDomain (re_free r) -∗
    um_destructor token r p t c s.
  Proof.
    iIntros "Hfn Hget Hcache Halloc Hfree
      (Hzero & Hword & %Hp & Htoken & Hpad & Hrecord & Hdata)".
    iApply (wp_ud_frame with "Hfn"). iIntros (f) "Ha Hunused".
    iApply (wps_ud_state with "Ha Hrecord"). iIntros "Ha Hrecord".
    iApply (wps_ud_cache with "Hcache Ha Hrecord"). iIntros "Ha Hrecord".
    ud_jump. iPoseProof (wp_Py_TYPE_word _ p t with "Hget") as "#Hread".
    iApply (wps_type_free _ _ _ _ _ _ _ (free_slot t (re_free r)) with
      "Hread [] Ha Hword Hfree [Hzero Htoken Hpad Hrecord Hdata Halloc] [Hunused]").
    - iApply read_cursor.
    - iIntros "Hword Hfree".
      iDestruct (um_pack_cells token p t c s 0 with
        "[$Hzero $Hword $Htoken $Hpad $Hrecord $Hdata]") as (h _) "Hblock"; first done.
      iPoseProof (wp_free_block with "Halloc Hblock") as "Hcall".
      iApply (wp_wand with "Hcall"). by iIntros (v) "_".
    - iIntros "Ha Hfree". by iFrame.
  Qed.
End Destructor.
