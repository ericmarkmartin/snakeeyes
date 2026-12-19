From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveFields Payload ListSlots MemCopyModel
  ListPreallocateArithmetic PrependCode PrependFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition pp_source a := a at{struct_tupleobject}ₗ "ob_item".

Definition pp_memcpy e f :=
  (Call (Val (pp_copy e))
    [AddrOf ((!{PtrOp} (Val (pp_stack f))) at_offset{void*, PtrOp, IntOp i32} (i2v 1 i32));
     AddrOf ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val (pp_args f))))
       at{struct_tupleobject} "ob_item");
     exact_bytes (pp_count f)])%E.

Section Copy.
  Context `{!refinedcG Σ}.

  Definition pp_tuple a q xs :=
    (loc_in_bounds a (ly_size struct_tupleobject) ∗ var_size a (length xs) ∗
       pp_source a ↦{q} list_bytes xs)%I.

  (* Only the tuple's pointer bytes are copied, including provenance.
     The callback receives borrowed pointers, with no new references. *)
  Lemma wp_pp_memcpy e f a q xs s v old (Φ : val -> iProp Σ) :
    pp_layout f -> val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    Z.of_nat (length xs) * 8 ∈ u64 -> length old = length (list_bytes xs) ->
    fntbl_entry (pp_copy e) memcpy_body -∗ pp_tuple a q xs -∗
    pp_stack f ↦ val_of_loc s -∗ pp_args f ↦ val_of_loc a -∗ pp_count f ↦ v -∗
    (s offset{void*}ₗ 1) ↦ old -∗
    (∀ r, pp_tuple a q xs -∗ pp_stack f ↦ val_of_loc s -∗ pp_args f ↦ val_of_loc a -∗
      pp_count f ↦ v -∗ (s offset{void*}ₗ 1) ↦ list_bytes xs -∗ Φ r) -∗
    WP pp_memcpy e f {{ Φ }}.
  Proof.
    iIntros ((_ & _ & _ & Ha & _ & _ & Hc & _ & Hs) Hv Hsize Hlen)
      "Hcopy (#Hbound & Hsize & Hsrc) Hs Ha Hc Hold Hnext".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hold") as "#HboundDst".
    rewrite /pp_memcpy /AddrOf. iApply wp_call_bind. iApply @wp_value. simpl.
    wp_bind. iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
    iApply (wp_ptr_offset _ _ s _ _ 1 with "HboundDst"); [apply val_to_of_loc|done|]. iNext.
    iPoseProof (read_local _ a Ha) as "#Harg".
    iPoseProof (read_cast with "Harg") as "#Hcast".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hbound Hcast") as "#Hitems".
    iApply ("Hitems" with "Ha"). iIntros "Ha".
    have Hn : Z.of_nat (length xs) ∈ u64.
    { change (0 ≤ Z.of_nat (length xs) * 8 ≤ 2^64-1) in Hsize.
      change (0 ≤ Z.of_nat (length xs) ≤ 2^64-1). lia. }
    iApply (wp_exact_bytes _ _ _ _ Hc Hv Hn Hsize with "Hc"). iIntros (bytes Hb) "Hc".
    have Hbytes : val_to_Z bytes u64 = Some (Z.of_nat (length (list_bytes xs))).
    { rewrite list_bytes_length Nat2Z.inj_mul Hb. f_equal. lia. }
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hlen Hbytes with "Hcopy Hold Hsrc") as "Hmem".
    iApply (wp_wand with "Hmem").
    iIntros (r) "(_ & Hdst & Hsrc)". by iApply ("Hnext" with "[$Hbound $Hsize $Hsrc] Hs Ha Hc Hdst").
  Qed.
End Copy.
