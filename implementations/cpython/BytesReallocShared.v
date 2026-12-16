From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell TruthOps SequenceCheck
  Increment CountWord GCHeader InitVar BytesViewGuard BytesNewFrame BytesNewMemory
  BytesNewAllocate BytesNewSize BytesReallocFrame BytesReallocGuard BytesReallocChoose
  BytesReallocDispatch BytesReallocSize BytesReallocFresh.
Require SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_shared_target (old n : Z) := if bool_decide (old < n) then "#16" else "#19".

Section Shared.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_shared_header p t flags old count :=
    (type_word p t ∗ type_flags t flags ∗ size_word p old ∗
      low_count p count ∗ upper_half p)%I.

  Lemma wp_br_shared e api get_size pv iv n p t flags old count Φ :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true ->
    0 < n -> 0 < old -> old ≠ n -> count ≠ 1 ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗
    (∀ s, br_saved s pv n p old -∗ pointer_word pv p -∗ br_shared_header p t flags old count -∗
      WPs Goto (br_shared_target old n) {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hold Hne Hshared)
      "Hentries Hcount Hp (Htype & Hflags & Hsize & Hlo & Hhi) Hnext".
    iApply (wp_br_positive _ _ _ _ _ _ _ _ _ _ _ _ Hi Htype Hn Hold Hne
      with "Hentries Hcount Hp Htype Hflags Hsize Hlo Hhi").
    iIntros (s) "([Ha Hb] & Hv & Ho & Ht) Hp Htype Hflags Hsize Hlo Hhi".
    rewrite /br_positive bool_decide_eq_true_2; last done.
    br_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Ho"). iIntros (o Ho) "Ho".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (v Hnew) "Hb".
    iApply (wp_order _ _ _ _ _ false _ Ho Hnew). iNext. iApply wps_if; first apply i2v_bool_Some.
    rewrite /br_shared_target. destruct (bool_decide (old < n));
      by iApply ("Hnext" with "[$Ha $Hb $Hv $Ho $Ht] Hp [$Htype $Hflags $Hsize $Hlo $Hhi]").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_br_grow e api get_size pv iv n p t flags count r xs refs Err R Φ :
    val_to_Z iv i64 = Some (Z.of_nat n) -> bytes_flag flags = true ->
    (0 < length xs < n)%nat -> count ≠ 1 ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    bytes_size_entries token (br_new e) -∗ bytes_bounds token n -∗
    low_count (bn_type (br_new e)) refs -∗ bytes_paths (br_new e) n Err R -∗
    br_copy_entries e p true -∗ pointer_word pv p -∗
    br_shared_header p t flags (Z.of_nat (length xs)) count -∗ (p +ₗ 32) ↦{r} xs -∗
    (br_shared_header p t flags (Z.of_nat (length xs)) count -∗ (p +ₗ 32) ↦{r} xs -∗
      br_fresh token e pv n xs refs Err R -∗ br_decrement e pv p Φ) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hg Hshared) "Hentries Hcount Halloc Hbounds Hclass Hpaths Hcopy
      Hp Hhead Hsrc Hnext".
    iApply (wp_br_shared _ _ _ _ _ _ _ _ _ (Z.of_nat (length xs)) _ _ Hi Htype
      ltac:(lia) ltac:(lia) ltac:(lia) Hshared with "Hentries Hcount Hp Hhead").
    iIntros (s) "Hs Hp Hhead". rewrite /br_shared_target bool_decide_eq_true_2; last lia.
    iApply (wps_br_from_size e s true with "Hs Hp").
    iApply (br_allocate_fresh _ _ _ true _ n _ r xs _ _ _ _ ltac:(lia) ltac:(lia)
      with "Halloc Hbounds Hclass Hpaths Hcopy Hsrc").
    iIntros "Hsrc Hfresh". by iApply ("Hnext" with "Hhead Hsrc Hfresh").
  Qed.
End Shared.
