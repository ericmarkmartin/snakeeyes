From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCControlState
  BytesNewCode BytesNewFrame BytesNewGuard BytesNewStatics.

Local Open Scope string_scope.

Local Opaque struct_runtime struct__Py_static_objects struct_bytes_singletons
  struct_bytesobject struct_varobject.

Section Empty.
  Context `{!refinedcG Σ}.

  Lemma wp_bytes_get_empty api rt :
    fntbl_entry api (impl_bytes_get_empty rt) -∗ loc_in_bounds rt (ly_size struct_runtime) -∗
    WP Call (Val api) [] {{ v, ⌜v = val_of_loc (bytes_empty rt)⌝ }}.
  Proof.
    iIntros "Hfn Hrt". iApply (wp_gc_local _ _ "empty" with "Hfn"); [done|done|done|].
    iIntros (a) "Ha". bytes_new_jump. wps_bind.
    iPoseProof (read_bytes_empty with "Hrt") as "#Hempty".
    iApply "Hempty". iIntros "_". iApply (wps_store _ _ _ PtrOp with "Ha");
      first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". wps_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". iApply wps_return.
    iSplitL; last done. by iApply (forget_word _ _ with "[$Ha]").
  Qed.

  Theorem wp_PyBytes_FromStringAndSize_empty e api src v :
    val_to_Z v i64 = Some 0%Z -> fntbl_entry api (bytes_new_body e) -∗
    fntbl_entry (bn_empty e) (impl_bytes_get_empty (bn_runtime e)) -∗
    loc_in_bounds (bn_runtime e) (ly_size struct_runtime) -∗
    WP call_index api src v {{ r, ⌜r = val_of_loc (bytes_empty (bn_runtime e))⌝ }}.
  Proof.
    iIntros (Hv) "Hfn Hempty Hrt".
    iApply (wp_bytes_dispatch _ _ _ _ _ _ Hv with "Hfn").
    iSplitR; first done.
    iIntros (a b c) "Ha Hb Hc".
    bytes_new_jump. wps_bind.
    iPoseProof (wp_bytes_get_empty with "Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "->". iApply wps_return.
    iPoseProof (forget_word with "Ha") as "Ha".
    iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
  Qed.
End Empty.
