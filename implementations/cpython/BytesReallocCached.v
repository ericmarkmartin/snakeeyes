From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells IndexError SharedRelease
  BytesViewGuard BytesNewFrame BytesNewCode BytesNewStatics BytesReallocFrame
  BytesReallocDispatch BytesReallocEmpty BytesReallocShared BytesReallocShrink
  BytesReallocStable.
Require SnakeEyes.CPython.UTF8FillCode SnakeEyes.CPython.TupleNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cached.
  Context `{!refinedcG Σ}.

  Lemma br_char_bound rt b :
    loc_in_bounds rt (ly_size struct_runtime) -∗ loc_in_bounds (bytes_char rt b) 0.
  Proof.
    iIntros "Hrt".
    iPoseProof (subobject_bound _ struct_runtime "static_objects" struct__Py_static_objects
      ltac:(by eexists) with "Hrt") as "Hstatic".
    iPoseProof (subobject_bound _ struct__Py_static_objects "singletons" struct_bytes_singletons
      ltac:(by eexists) with "Hstatic") as "Hsingletons".
    iPoseProof (subobject_bound _ struct_bytes_singletons "bytes_characters"
      (mk_array_layout struct_bytes_character 256) ltac:(by eexists) with "Hsingletons") as "Hchars".
    iPoseProof (bytes_char_bounds _ b with "Hchars") as "Hchar".
    iApply (loc_in_bounds_shorten with "Hchar"). lia.
  Qed.

  Theorem wp_br_clear_counted e api get_size pv iv p t flags old count :
    val_to_Z iv i64 = Some 0 -> bytes_flag flags = true -> 0 < old -> 1 < count ->
    br_entries e api get_size -∗ br_release_code e -∗
    fntbl_entry (bn_empty (br_new e)) (impl_bytes_get_empty (bn_runtime (br_new e))) -∗
    loc_in_bounds (bn_runtime (br_new e)) (ly_size struct_runtime) -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗
    WP call_index api pv iv {{ v, ⌜v = i2v 0 i32⌝ ∗
      pointer_word pv (bytes_empty (bn_runtime (br_new e))) ∗
      br_shared_header p t flags old (after_shared_release count) }}.
  Proof.
    iIntros (Hi Htype Hold Hcount) "Hentries Hdrop Hempty Hrt Hp (Htype & Hflags & Hsize & Hlo & Hhi)".
    iApply (wp_br_to_empty _ _ _ _ _ _ _ _ _ _ Hi Htype Hold
      with "Hentries Hempty Hrt Hp Htype Hflags Hsize").
    iIntros "Hp Htype Hflags Hsize".
    iApply (wp_br_release _ _ t flags old _ _ Hcount with "Hdrop [$Htype $Hflags $Hsize $Hlo $Hhi]").
    by iIntros "$"; iFrame.
  Qed.

  Theorem wp_br_char_counted e api get_size pv iv p t flags old count r b :
    val_to_Z iv i64 = Some 1 -> bytes_flag flags = true -> 1 < old -> 1 < count ->
    br_entries e api get_size -∗ br_release_code e -∗
    fntbl_entry (br_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (br_start e) UTF8FillCode.impl_PyBytes_AS_STRING -∗ loc_in_bounds p 40 -∗
    fntbl_entry (br_from e) (bytes_new_body (br_new e)) -∗
    loc_in_bounds (bn_runtime (br_new e)) (ly_size struct_runtime) -∗
    pointer_word pv p -∗ br_shared_header p t flags old count -∗ (p +ₗ 32) ↦{r} [MByte b None] -∗
    WP call_index api pv iv {{ v, ⌜v = i2v 0 i32⌝ ∗
      pointer_word pv (bytes_char (bn_runtime (br_new e)) b) ∗
      br_shared_header p t flags old (after_shared_release count) ∗ (p +ₗ 32) ↦{r} [MByte b None] }}.
  Proof.
    iIntros (Hi Htype Hold Hcount) "Hentries Hdrop Hcount Hstart Hb Hfrom #Hrt Hp Hhead Hsrc".
    iApply (wp_br_shrink_char _ _ _ _ _ _ _ _ _ count _ _ _ Hi Htype Hold ltac:(lia)
      with "Hentries Hcount Hstart Hb Hfrom Hrt Hp Hhead Hsrc").
    iIntros "Hhead Hsrc Hp". iApply (wp_br_release _ _ _ _ _ _ _ Hcount with "Hdrop Hhead").
    iIntros "Hhead". iRight. iExists _. iFrame "Hp". iSplitR; first by iApply br_char_bound.
    by iIntros "Hp"; iFrame.
  Qed.
End Cached.
