From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen
  BufferStorage UTF8FillCode MemCopyModel BytesAddress BytesNewFrame BytesNewAmount
  BytesReallocFrame BytesReallocGuard BytesReallocUnpack BytesReallocDrop BytesReallocSize.

Local Open Scope string_scope.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* On a successful shared growth the constructor supplied a new
     writable payload. The copy length is exactly the old logical size,
     which excludes the old trailing NUL. *)
  Lemma wps_br_copy e s pv p q n r xs Φ :
    (length xs ≤ n)%nat ->
    fntbl_entry (br_start e) impl_PyBytes_AS_STRING -∗
    fntbl_entry (bn_copy (br_new e)) memcpy_body -∗
    loc_in_bounds p 40 -∗ loc_in_bounds q 40 -∗
    br_saved s pv (Z.of_nat n) p (Z.of_nat (length xs)) -∗ pointer_word pv q -∗
    (p +ₗ 32) ↦{r} xs -∗ byte_block (q +ₗ 32) n -∗
    (pointer_word pv q -∗ (p +ₗ 32) ↦{r} xs -∗ br_payload q xs n -∗
      br_decrement e pv p Φ) -∗
    WPs Goto "#17" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros (Hn) "#Hstart Hcopy #Hp #Hq ([Ha Hb] & Hv & Ho & Ht) Hslot Hsrc Hdst Hnext".
    iPoseProof (read_cursor (br_pv s) pv) as "#Hlocal".
    iPoseProof (read_word _ _ _ q with "Hlocal") as "#Harg".
    iPoseProof (read_bytes_address with "Hstart Hq Harg") as "#Hdest".
    iPoseProof (read_cursor (br_v s) p) as "#Hptr".
    iPoseProof (read_bytes_address with "Hstart Hp Hptr") as "#Hsource".
    br_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hdest" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
    iApply ("Hsource" with "Hv"). iIntros "Hv".
    iApply (wp_bytes_unsigned with "Ho"). iIntros (u Hu) "Ho".
    iEval (rewrite (split_block _ _ _ Hn)) in "Hdst".
    iDestruct "Hdst" as "[(%raw & %Hraw & Hdst) Htail]".
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hraw Hu with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (x) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. br_jump.
    iApply (wps_br_drop e s pv (Z.of_nat n) p (Z.of_nat (length xs))
      with "[$Ha $Hb $Hv $Ho $Ht]").
    by iApply ("Hnext" with "Hslot Hsrc [$Hdst $Htail]").
  Qed.
End Copy.
