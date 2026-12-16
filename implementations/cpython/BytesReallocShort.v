From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask Increment UTF8FillCode
  MemCopyModel BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory BytesNewAllocate
  BytesNewSize BytesNew BytesReallocFrame BytesReallocDispatch BytesReallocSize
  BytesReallocShared BytesReallocShrink.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope Z_scope.

Section PrefixCopy.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_short_result e pv bs refs (Err R : iProp Σ) :=
    ((pointer_word pv NULL_loc ∗ Err ∗ low_count (bn_type (br_new e)) refs) ∨
      ∃ q, pointer_word pv q ∗ bytes_record token (br_new e) q (length bs) ∗
        (q +ₗ 32) ↦ scan_bytes bs ∗ low_count (bn_type (br_new e)) (incremented refs) ∗ R)%I.

  (* For lengths greater than one, only the prefix being retained
     needs to be borrowed. The public constructor, unlike the private
     helper, produces a canonical NULL on failure. *)
  Theorem wp_br_shrink_many e api get_size pv iv p t flags old count r bs refs Err R
      (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some (Z.of_nat (length bs)) -> bytes_flag flags = true ->
    1 < Z.of_nat (length bs) < old -> count ≠ 1 ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (br_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    fntbl_entry (br_from e) (bytes_new_body (br_new e)) -∗
    fntbl_entry (bn_copy (br_new e)) memcpy_body -∗
    bytes_size_entries token (br_new e) -∗ bytes_bounds token (length bs) -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) (length bs) Err R -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗ (p +ₗ 32) ↦{r} scan_bytes bs -∗
    (br_shared_header p t flags old count -∗ (p +ₗ 32) ↦{r} scan_bytes bs -∗
      br_short_result e pv bs refs Err R -∗ br_decrement e pv p Φ) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hshared) "Hentries Hcount Hstart Hb Hfrom Hcopy Hsize Hbounds
      Hclass Hpaths Hp Hhead Hsrc Hdrop".
    iApply (wp_br_shrink _ _ _ _ _ _ _ _ _ old _ _ Hi Htype ltac:(lia) Hshared
      with "Hentries Hcount Hstart Hb Hp Hhead").
    iIntros "Hhead". iIntros (v Hv).
    iPoseProof (wp_PyBytes_FromStringAndSize_canonical _ _ _ (p +ₗ 32) r _ _ (Some bs)
      _ _ _ Hv ltac:(lia) ltac:(lia) with "Hfrom Hcopy Hsize Hbounds Hclass Hpaths [$Hsrc]")
      as "Hcall"; first done.
    iApply (wp_wand with "Hcall").
    iIntros (u) "(%Hcanon & [_ Hsrc] & [[%Hnull Herr]|(%q & %Hq & _ & Hfresh)])".
    - destruct Hcanon as [q ->]. rewrite val_to_of_loc in Hnull. injection Hnull as ->.
      iExists NULL_loc. iSplit; first done. iIntros "Hp".
      iApply ("Hdrop" with "Hhead Hsrc"). iLeft. by iFrame.
    - iExists q. iSplit; first by iPureIntro; apply Hq. iIntros "Hp".
      iApply ("Hdrop" with "Hhead Hsrc"). iRight. iExists q. by iFrame.
  Qed.
End PrefixCopy.
