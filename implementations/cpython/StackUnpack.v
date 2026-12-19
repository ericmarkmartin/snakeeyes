From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory PointerArray.
From SnakeEyes.CPython Require Import Payload ProtocolCode DictCountCode MemoryGC ArrayCopy
  TupleNewFrame TuplePutCode VectorDictFrame KeywordProtocol StackUnpackFrame StackUnpackGuard
  StackUnpackSize StackUnpackTuple StackUnpackStart StackUnpackScan StackUnpackFill.

Local Open Scope Z_scope.

Section Unpack.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition su_entries dict e :=
    (fntbl_entry (vk_unpack dict) (su_body dict e) ∗
     fntbl_entry (vk_size dict) impl_PyDict_GET_SIZE ∗
     fntbl_entry (su_type e) ProtocolCode.impl_Py_TYPE ∗
     fntbl_entry (su_set e) impl_PyTuple_SET_ITEM)%I.

  Definition su_inputs dict e t src k slot names xs rows Φ :=
    (∃ q, pointer_array src q xs ∗ copy_refs (su_retain e) xs
      (pointer_array src q xs -∗ su_scan e k rows 0
        (su_filled token dict e t slot names xs rows Φ)))%I.

  (* All source loans are requested after the tuple allocation. This
     requires the original keyword count to be justified at traversal,
     including when allocation ran code that could mutate the dict. *)
  Definition su_created dict e t src k slot xs rows (Φ : val -> iProp Σ) r :=
    ((⌜r = val_of_loc NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
      ∃ names, ⌜r = val_of_loc names⌝ ∗ loc_in_bounds names (ly_size struct_tupleobject) ∗
        tuple_cleared names (Z.of_nat (length rows)) ∗
        su_inputs dict e t src k slot names xs rows Φ)%I.

  Definition su_new dict e t src k slot xs rows Φ :=
    (∀ iv, ⌜val_to_Z iv i64 = Some (Z.of_nat (length rows))⌝ -∗
      WP Call (Val (su_tuple e)) [Val iv] {{ su_created dict e t src k slot xs rows Φ }})%I.

  Lemma su_copy_wand retain xs P Q :
    copy_refs retain xs P -∗ (P -∗ Q) -∗ copy_refs retain xs Q.
  Proof.
    induction xs as [|x rest IH]; iIntros "Hcopy Hnext"; first by iApply "Hnext".
    iApply (wp_wand with "Hcopy"). iIntros (r) "[$ Hrest]". by iApply (IH with "Hrest Hnext").
  Qed.

  (* Both counts are known when the allocation starts. Resolve the
     actual entries only after the constructor returns, so a reentrant
     change of value or key order need not preserve a stale snapshot. *)
  Definition su_snapshot dict e t src k slot n m (Φ : val -> iProp Σ) r :=
    ((⌜r = val_of_loc NULL_loc⌝ ∗ Φ (val_of_loc NULL_loc)) ∨
      ∃ names xs rows, ⌜r = val_of_loc names ∧ length xs = n ∧ length rows = m⌝ ∗
        loc_in_bounds names (ly_size struct_tupleobject) ∗ tuple_cleared names (Z.of_nat m) ∗
        su_inputs dict e t src k slot names xs rows Φ)%I.

  Definition su_allocate dict e t src k slot n m Φ :=
    (∀ iv, ⌜val_to_Z iv i64 = Some (Z.of_nat m)⌝ -∗
      WP Call (Val (su_tuple e)) [Val iv] {{ su_snapshot dict e t src k slot n m Φ }})%I.

  Theorem wp_unpack_snapshot dict e t src v k slot n m Φ :
    val_to_Z v i64 = Some (Z.of_nat n) ->
    su_entries dict e -∗ dict_size k (Z.of_nat m) -∗
    (dict_size k (Z.of_nat m) -∗ su_report e t Φ ∧
      (⌜su_over n m = false⌝ -∗
        malloc_api (aligned_ticket token) MemDomain (su_malloc e) ∗
        free_api token MemDomain (su_free e) ∗ su_allocate dict e t src k slot n m Φ)) -∗
    WP kw_unpack_call dict t src v k slot {{ Φ }}.
  Proof.
    iIntros (Hv) "(Hfn & Hsize & #Htype & #Hset) Hdict Hnext".
    iApply (wp_unpack_storage token _ _ _ _ _ _ _ _ _ _ Hv with "Hfn Hsize Hdict").
    iIntros "Hdict". iSpecialize ("Hnext" with "Hdict"). iSplit.
    - by iDestruct "Hnext" as "[$ _]".
    - iIntros (Hfit). iDestruct "Hnext" as "[_ Hnext]".
      iDestruct ("Hnext" with "[]") as "($ & $ & Hnew)"; first done.
      iIntros (iv Hiv). iApply (wp_wand with "(Hnew [])"); first done.
      iIntros (ret) "Hcase". iDestruct "Hcase" as "[Herror|Hok]"; first by iLeft.
      iDestruct "Hok" as (names xs rows (-> & <- & <-)) "(#Hb & Htuple & Hinputs)".
      iRight. iExists names. iSplit; first done.
      iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
      iDestruct "Hinputs" as (q) "[Hsrc Hcopy]".
      iApply (wps_su_start with "Hsrc [Hcopy Htuple]").
      apply su_extent in Hfit. rewrite /su_bytes in Hfit.
      have Hbound : Z.of_nat (length rows) ≤ max_int i64 by lia.
      iApply (su_copy_wand with "Hcopy").
      iIntros "Hscan Hsrc".
      by iApply (wps_su_fill_rows _ _ _ _ _ _ _ _ _ _ _ Hbound
        with "Htype Hset Hb Htuple (Hscan Hsrc)").
  Qed.

  Theorem wp__PyStack_UnpackDict dict e t src v k slot xs rows Φ :
    val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    su_entries dict e -∗ dict_size k (Z.of_nat (length rows)) -∗
    (dict_size k (Z.of_nat (length rows)) -∗ su_report e t Φ ∧
      (⌜su_over (length xs) (length rows) = false⌝ -∗
        malloc_api (aligned_ticket token) MemDomain (su_malloc e) ∗
        free_api token MemDomain (su_free e) ∗ su_new dict e t src k slot xs rows Φ)) -∗
    WP kw_unpack_call dict t src v k slot {{ Φ }}.
  Proof.
    iIntros (Hv) "Hentries Hdict Hnext".
    iApply (wp_unpack_snapshot _ _ _ _ _ _ _ _ _ _ Hv with "Hentries Hdict").
    iIntros "Hdict". iDestruct ("Hnext" with "Hdict") as "Hnext". iSplit.
    - by iDestruct "Hnext" as "[$ _]".
    - iIntros (Hfit). iDestruct "Hnext" as "[_ Hnext]".
      iDestruct ("Hnext" with "[]") as "($ & $ & Hnew)"; first done.
      iIntros (iv Hiv). iApply (wp_wand with "(Hnew [])"); first done.
      iIntros (ret) "Hcase". iDestruct "Hcase" as "[Herror|Hok]"; first by iLeft.
      iDestruct "Hok" as (names ->) "Hok". iRight.
      iExists names, xs, rows. by iFrame.
  Qed.
End Unpack.
