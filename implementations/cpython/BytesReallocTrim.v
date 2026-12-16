From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask Increment SharedRelease
  UTF8FillCode MemCopyModel BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory
  BytesNewAllocate BytesNewSize BytesReallocFrame BytesReallocDispatch BytesRealloc
  BytesReallocShared BytesReallocShort BytesReallocStable.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope Z_scope.

Section Trim.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_trimmed e pv bs refs (Err R : iProp Σ) (v : val) :=
    ((⌜v = i2v (-1) i32⌝ ∗ pointer_word pv NULL_loc ∗ Err ∗ low_count (bn_type (br_new e)) refs) ∨
     (⌜v = i2v 0 i32⌝ ∗ ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q (length bs) ∗
       (q +ₗ 32) ↦ scan_bytes bs ∗ low_count (bn_type (br_new e)) (incremented refs) ∗ R))%I.

  Theorem wp_br_trim_counted e api get_size pv iv p t flags old count r bs refs Err R :
    val_to_Z iv i64 = Some (Z.of_nat (length bs)) -> bytes_flag flags = true ->
    1 < Z.of_nat (length bs) < old -> 1 < count ->
    br_entries e api get_size -∗ br_release_code e -∗
    fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (br_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    fntbl_entry (br_from e) (bytes_new_body (br_new e)) -∗
    fntbl_entry (bn_copy (br_new e)) memcpy_body -∗
    bytes_size_entries token (br_new e) -∗ bytes_bounds token (length bs) -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) (length bs) Err R -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗ (p +ₗ 32) ↦{r} scan_bytes bs -∗
    WP call_index api pv iv {{ v,
      br_shared_header p t flags old (after_shared_release count) ∗ (p +ₗ 32) ↦{r} scan_bytes bs ∗
      br_trimmed e pv bs refs Err R v }}.
  Proof.
    iIntros (Hi Htype Hn Hcount) "Hentries Hdrop Hread Hstart Hb Hfrom Hcopy Hsize Hbounds
      Hclass Hpaths Hp Hhead Hsrc".
    iApply (wp_br_shrink_many _ _ _ _ _ _ _ _ _ _ count _ _ _ _ _ _ Hi Htype Hn ltac:(lia)
      with "Hentries Hread Hstart Hb Hfrom Hcopy Hsize Hbounds Hclass Hpaths Hp Hhead Hsrc").
    iIntros "Hhead Hsrc Hresult".
    iApply (wp_br_release _ _ _ _ _ _ _ Hcount with "Hdrop Hhead"). iIntros "Hhead".
    iDestruct "Hresult" as "[[Hp Herr]|(%q & Hp & Hrecord & Hrest)]".
    - iLeft. iExists true. iSplitL "Hp".
      { iDestruct "Hp" as "[%Ha Hp]". iExists (val_of_loc NULL_loc). iFrame. iSplit; last done.
        by iPureIntro; split; [apply val_to_of_loc|done]. }
      iIntros "Hp". iFrame "Hhead Hsrc". iLeft. iSplit; first done. iFrame "Herr".
      by iApply (br_null_exact with "Hp").
    - iAssert (loc_in_bounds q 0) as "#Hq".
      { iDestruct "Hrecord" as "((_ & #Hq & _) & _)".
        iApply (loc_in_bounds_shorten with "Hq"). lia. }
      iRight. iExists q. iFrame "Hp Hq". iIntros "Hp". iFrame "Hhead Hsrc".
      iRight. iSplit; first done. iExists q. by iFrame.
  Qed.
End Trim.
