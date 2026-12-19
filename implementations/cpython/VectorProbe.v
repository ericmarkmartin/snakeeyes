From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativeAdequacy NativeTable NativeFraming.
From SnakeEyes.CPython Require Import Probe GCHeader ObjectDropType VectorCallCode
  VectorFields VectorFunction MemCopyModel VectorCopyModel VectorImage.

(* Only four addresses participate in slot lookup. The other
   dispatcher symbols play no role until after this function returns. *)
Definition probe_env (at_inline at_flag at_type at_copy : addr) : vector_symbols :=
  {| vc_feature := fn_loc at_flag; vc_type := fn_loc at_type; vc_copy := fn_loc at_copy;
     vc_inline := fn_loc at_inline; vc_get := NULL_loc; vc_count := NULL_loc;
     vc_check := NULL_loc; vc_fallback := NULL_loc; vc_dispatch := NULL_loc |}.

Definition probe_link a b c d σ :=
  σ.(st_fntbl) !! a = Some (vector_inline_body (probe_env a b c d)) ∧
  σ.(st_fntbl) !! b = Some VectorCallCode.impl_PyType_HasFeature ∧
  σ.(st_fntbl) !! c = Some VectorCallCode.impl_Py_TYPE ∧
  σ.(st_fntbl) !! d = Some memcpy_body.

Definition vector_probe a p := invoke_c a [val_of_loc p].

Theorem vector_probe_safe a b c d σ p target t flags off vf vo :
  probe_link a b c d σ -> heap_state_invariant σ.(st_heap) ->
  vector_image σ.(st_heap) p target t flags off vf vo ->
  adequate (Λ:=c_lang) NotStuck (vector_probe a p) σ (λ r τ,
    τ.(st_fntbl) = σ.(st_fntbl) ∧ r = val_of_loc (pointer target) ∧
    extends_heap σ.(st_heap) τ.(st_heap)).
Proof.
  intros (Hinline & Hflags & Htype & Hcopy) Hvalid Himage.
  apply (borrowed_adequacy nativeΣ); first done.
  intros G. iIntros "#Htable H".
  iDestruct (native_entry _ _ _ Hinline with "Htable") as "#Hinline".
  iDestruct (native_entry _ _ _ Hflags with "Htable") as "#Hflags".
  iDestruct (native_entry _ _ _ Htype with "Htable") as "#Htype".
  iDestruct (native_entry _ _ _ Hcopy with "Htable") as "#Hcopy".
  iPoseProof (wp_copy_word_model with "Hcopy") as "#Hword".
  iPoseProof (wp_Py_TYPE_word _ p t with "Htype") as "#Hget".
  iDestruct (lend_vector _ _ _ _ _ _ _ _ Himage with "H") as "[Hcells Hclose]".
  iPoseProof (read_vector_storage (probe_env a b c d) p target (VectorInfo t flags off 1)
    (type_word p t) 1 vf 1 vo with "Hinline Hflags Hget Hword") as "#Hread".
  iApply ("Hread" with "Hcells"). iIntros "Hcells". iSplit; first done.
  by iApply "Hclose".
Qed.
