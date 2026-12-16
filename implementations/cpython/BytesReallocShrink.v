From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UCS4Widen UTF8FillCode
  BytesAddress BytesViewGuard BytesNewFrame BytesNewStatics BytesNewCharacter
  BytesReallocFrame BytesReallocGuard BytesReallocDispatch BytesReallocDrop
  BytesReallocSize BytesReallocShared.
Require SnakeEyes.CPython.BytesNewCode SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Shrink.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_shorten e pv p n Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ WP call_index (br_from e) (p +ₗ 32) v {{ r,
       ∃ q, ⌜r = val_of_loc q⌝ ∗ (pointer_word pv q -∗ br_decrement e pv p Φ) }})%I.

  Lemma wp_br_shrink e api get_size pv iv n p t flags old count Φ :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true -> 0 < n < old -> count ≠ 1 ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (br_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗
    (br_shared_header p t flags old count -∗ br_shorten e pv p n Φ) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hshared) "Hentries Hcount Hstart Hbound Hp Hhead Hnext".
    iApply (wp_br_shared _ _ _ _ _ _ _ _ _ old _ _ Hi Htype
      ltac:(lia) ltac:(lia) ltac:(lia) Hshared with "Hentries Hcount Hp Hhead").
    iIntros (s) "([Ha Hb] & Hv & Ho & Ht) Hp Hhead".
    rewrite /br_shared_target bool_decide_eq_false_2; last lia.
    iPoseProof ("Hnext" with "Hhead") as "Hfrom".
    iPoseProof (read_cursor (br_v s) p) as "#Harg".
    iPoseProof (read_bytes_address with "Hstart Hbound Harg") as "#Hdata".
    br_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hdata" with "Hv"). iIntros "Hv".
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply (wp_wand with "(Hfrom [])"); first done. iIntros (r) "(%q & -> & Hdrop)".
    iPoseProof (forget_word with "Hp") as "Hp".
    iApply (wps_word with "[] Ha Hp"); first iApply read_cursor. iIntros "Ha Hp".
    br_jump. by iApply (wps_br_drop e s pv n p old with "[$Ha $Hb $Hv $Ho $Ht] (Hdrop Hp)").
  Qed.

  (* A one-byte shrink goes through the public counted constructor.
     It reads only the first byte and selects the cached object. *)
  Theorem wp_br_shrink_char e api get_size pv iv p t flags old count r b Φ :
    val_to_Z iv i64 = Some 1 -> bytes_flag flags = true -> 1 < old -> count ≠ 1 ->
    br_entries e api get_size -∗ fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (br_start e) impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    fntbl_entry (br_from e) (bytes_new_body (br_new e)) -∗
    loc_in_bounds (bn_runtime (br_new e)) (ly_size BytesNewCode.struct_runtime) -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗
    (p +ₗ 32) ↦{r} [MByte b None] -∗
    (br_shared_header p t flags old count -∗ (p +ₗ 32) ↦{r} [MByte b None] -∗
      pointer_word pv (bytes_char (bn_runtime (br_new e)) b) -∗ br_decrement e pv p Φ) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn Hshared) "Hentries Hcount Hstart Hb Hfrom Hrt Hp Hhead Hsrc Hdrop".
    iApply (wp_br_shrink _ _ _ _ _ _ _ _ _ old _ _ Hi Htype ltac:(lia) Hshared
      with "Hentries Hcount Hstart Hb Hp Hhead").
    iIntros "Hhead". iIntros (v Hv).
    iPoseProof (wp_PyBytes_FromStringAndSize_char _ _ _ _ _ _ Hv with "Hfrom Hrt Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "[-> Hsrc]".
    iExists _. iSplit; first done. by iApply ("Hdrop" with "Hhead Hsrc").
  Qed.
End Shrink.
