From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import BufferStorage IndexError BytesNewCode BytesNewFrame
  BytesNewStatics BytesNewEmpty ByteArrayConcatFrame ByteArrayConcatLength
  BytesConcatFrame BytesConcatOutput BytesConcatAllocate BytesConcatNew.

Local Open Scope string_scope.

Section Empty.
  Context `{!refinedcG Σ}.

  Lemma bc_empty_bound rt :
    loc_in_bounds rt (ly_size struct_runtime) -∗ loc_in_bounds (bytes_empty rt) 40.
  Proof.
    iIntros "#Hrt".
    iPoseProof (subobject_bound _ struct_runtime "static_objects" struct__Py_static_objects
      ltac:(by eexists) with "Hrt") as "#Hstatic".
    iPoseProof (subobject_bound _ struct__Py_static_objects "singletons" struct_bytes_singletons
      ltac:(by eexists) with "Hstatic") as "#Hsingletons".
    iPoseProof (subobject_bound _ struct_bytes_singletons "bytes_empty" struct_bytesobject
      ltac:(by eexists) with "Hsingletons") as "#Hbytes".
    rewrite /bytes_empty. rewrite /GetMemberLoc /= !shift_loc_0. done.
  Qed.

  (* Both descriptors can be empty even when neither operand is an
     exact bytes object. The constructor then returns the singleton.
     Only a zero-byte permission is required at its data address. *)
  Lemma bc_request_empty e d s (Φ : val -> iProp Σ) :
    fntbl_entry (ac_from (bc_buffers e)) (bytes_new_body d) -∗
    fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) -∗
    loc_in_bounds (bn_runtime d) (ly_size struct_runtime) -∗
    bc_lengths s 0 0 (bc_fill e s (bytes_empty (bn_runtime d)) 0 0
      (Φ (val_of_loc (bytes_empty (bn_runtime d))))) -∗
    bc_request e s 0 0 Φ.
  Proof.
    iIntros "Hctor Hempty #Hrt Hfill". iIntros (v Hv) "Hleft Hright".
    iPoseProof (wp_PyBytes_FromStringAndSize_empty d _ NULL_loc v Hv
      with "Hctor Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iPoseProof (bc_empty_bound with "Hrt") as "#Hb".
    iRight. iExists (bytes_empty (bn_runtime d)). iSplit; first done. iFrame "Hb".
    iSplitR.
    - iExists []. iSplit; first done. rewrite heap_mapsto_nil.
      iApply (loc_in_bounds_offset with "Hb"); [done| |]; destruct (bytes_empty (bn_runtime d)); simpl; lia.
    - by iApply ("Hfill" with "Hleft Hright").
  Qed.
End Empty.
