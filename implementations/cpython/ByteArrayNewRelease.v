From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import Increment Immortal CountWord GCHeader GCReference
  ReleaseCode Decrement ObjectDropType ObjectDrop ObjectRelease ByteArrayExports
  ByteArrayNewStorage ByteArrayNewRow ByteArrayDrop ByteArrayDealloc
  ByteArrayDropBlocks ByteArrayReclaim.
Require SnakeEyes.CPython.ByteArrayNewCode SnakeEyes.CPython.ObjectDropCode.

Section Release.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition array_release_entries api rt r d :=
    (fntbl_entry api (impl_Py_DECREF (re_dealloc r) (re_mortal r)) ∗
      fntbl_entry (re_mortal r) impl__Py_IsImmortal ∗
      fntbl_entry (re_dealloc r) (ObjectDropCode.impl__Py_Dealloc rt (re_type r)) ∗
      fntbl_entry (re_type r) ObjectDropCode.impl_Py_TYPE ∗
      fntbl_entry (re_slot r) (array_drop_body d) ∗
      fntbl_entry (ad_get d) ByteArrayNewCode.impl_Py_TYPE)%I.

  Definition array_release_services api rt r d :=
    (array_release_entries api rt r d ∗ free_api token MemDomain (ad_mem d) ∗
      free_api token ObjectDomain (re_free r))%I.

  Theorem wp_array_dispose api rt r d p t :
    array_release_services api rt r d -∗ release_fields rt r t -∗
    array_object token p t -∗ array_dispose token p -∗
    WP call_ptr api p {{ _, release_fields rt r t }}.
  Proof.
    iIntros "((Hdec & Hcheck & Hdealloc & Hget & Hslot & Htype) & Hmem & Hobj)
      (Htrace & Hdestructor & Hfree) (%Hp & Hticket & Hword & Hlo & Hhi)
      (Hunused & Hexports & Hbase)".
    iPoseProof (last_word with "Hlo Hhi") as "Hword1".
    iApply (wp_decrement_mortal with "Hdec Hcheck Hword1"); first done.
    rewrite /release_next /=. iIntros "Hzero".
    iApply (wp__Py_Dealloc _ _ _ _ _ _ None with "Hdealloc Hget Hword Hdestructor Htrace").
    iIntros "Hword Hdestructor Htrace".
    iPoseProof (wp_bytearray_dealloc _ _ _ _ (free_slot t (re_free r))
      with "Hslot Hexports [Hunused Hbase Hticket Hzero Hword Hfree Htype Hmem Hobj]") as "Hcall".
    { iIntros "Hexports".
      iApply (reclaim_array _ _ _ _ _ Hp
        with "Htype Hmem Hobj Hticket Hzero Hword Hfree [$Hunused $Hexports $Hbase]"). }
    iApply (wp_wand with "Hcall"). iIntros (u) "Hfree". by iFrame.
  Qed.

  Corollary wp_release_new_array api rt r d p t n data :
    array_data_length n data ->
    array_release_services api rt r d -∗ release_fields rt r t -∗
    array_object token p t -∗ array_row token p n data -∗
    WP call_ptr api p {{ _, release_fields rt r t }}.
  Proof.
    iIntros (Hlen) "Hentries Hfields Howner Hrow".
    iApply (wp_array_dispose with "Hentries Hfields Howner"). by iApply (dispose_array_row with "Hrow").
  Qed.
End Release.
