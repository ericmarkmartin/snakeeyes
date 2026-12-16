From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells Increment SharedRelease
  BytesViewGuard BytesNewFrame BytesNewMemory BytesNewAllocate BytesNewSize
  BytesReallocFrame BytesReallocDispatch BytesReallocFresh BytesReallocEmpty
  BytesReallocShared BytesReallocStable.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope Z_scope.

Section Grow.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition br_growth e p xs :=
    (if bool_decide (xs = [] :> val) then emp
     else fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT ∗ br_copy_entries e p true)%I.

  Theorem wp_br_grow_counted e api get_size pv iv n p t flags count r xs refs Err R :
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true ->
    (length xs < n)%nat -> 1 < count ->
    br_entries e api get_size -∗ br_growth e p xs -∗ br_release_code e -∗
    bytes_size_entries token (br_new e) -∗ bytes_bounds token n -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) n Err R -∗
    pointer_word pv p -∗ br_shared_header p t flags (Z.of_nat (length xs)) count -∗
    (p +ₗ 32) ↦{r} xs -∗
    WP call_index api pv iv {{ v,
      br_shared_header p t flags (Z.of_nat (length xs)) (after_shared_release count) ∗
      (p +ₗ 32) ↦{r} xs ∗ br_replaced token e pv n xs refs Err R v }}.
  Proof.
    iIntros (Hi Htype Hg Hcount) "Hentries Hgrowth Hdrop Halloc Hbounds Hclass Hpaths Hp Hhead Hsrc".
    rewrite /br_growth. case_bool_decide as Hemp.
    - subst xs. iDestruct "Hhead" as "(Htype & Hflags & Hsize & Hlo & Hhi)".
      iApply (wp_br_from_empty _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Htype ltac:(lia)
        with "Hentries Halloc Hbounds Hclass Hpaths Hp Htype Hflags Hsize").
      iIntros "Htype Hflags Hsize Hfresh".
      iApply (br_release_fresh _ _ _ _ t flags 0 count _ _ _ _ _ _ Hcount
        with "Hdrop [$Htype $Hflags $Hsize $Hlo $Hhi] Hfresh"). by iIntros (v) "$ $".
    - iDestruct "Hgrowth" as "[Hread Hcopy]".
      have Hpos : (0 < length xs < n)%nat by destruct xs; simpl in *; [done|lia].
      iApply (wp_br_grow _ _ _ _ _ _ _ _ _ _ count _ xs _ _ _ _ Hi Htype Hpos ltac:(lia)
        with "Hentries Hread Halloc Hbounds Hclass Hpaths Hcopy Hp Hhead Hsrc").
      iIntros "Hhead Hsrc Hfresh".
      iApply (br_release_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcount with "Hdrop Hhead Hfresh").
      by iIntros (v) "$ $".
  Qed.
End Grow.
