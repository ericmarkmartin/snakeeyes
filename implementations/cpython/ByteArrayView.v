From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Unary.
From SnakeEyes.CPython Require Import Fields ReserveCells Payload ByteArrayViewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma bytearray_layout :
  ly_size struct_bytearrayobject = 56%nat ∧
  offset_of (sl_members struct_bytearrayobject) "ob_alloc" = Some 24%nat ∧
  offset_of (sl_members struct_bytearrayobject) "ob_bytes" = Some 32%nat ∧
  offset_of (sl_members struct_bytearrayobject) "ob_start" = Some 40%nat ∧
  offset_of (sl_members struct_bytearrayobject) "ob_exports" = Some 48%nat ∧
  impl_Py_SIZE = ContainerCode.impl_Py_SIZE.
Proof. done. Qed.

Ltac bytearray_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section View.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  (* The logical start may differ from the allocation base. For
     zero-length arrays CPython skips this field and returns the
     process-wide one-byte zero array. *)
  Definition array_start p q k :=
    (loc_in_bounds p 56 ∗ ⌜has_layout_loc (p +ₗ 40) void*⌝ ∗ (p +ₗ 40) ↦{q} val_of_loc k)%I.

  Definition array_route p q (n : Z) k empty :=
    if decide (n = 0) then ⌜k = empty⌝%I else array_start p q k.

  Lemma read_array_start a p q k :
    has_layout_loc a void* ->
    ⊢ reads_ptr (a ↦ val_of_loc p ∗ array_start p q k)
      (use{PtrOp} ((!{PtrOp} (Val a)) at{struct_bytearrayobject} "ob_start"))%E k.
  Proof.
    intros Ha. iIntros "!>" (Φ) "[Ha (#Hb & %Hl & Hstart)] Hnext".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member _ _ p struct_bytearrayobject "ob_start" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_deref with "Hstart"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hstart". rewrite mem_cast_id_loc.
    iApply ("Hnext" with "[$Ha Hstart]"). by iFrame "Hb Hstart".
  Qed.

  Lemma read_PyByteArray_AS_STRING api empty size p q n k P :
    fntbl_entry api (impl_PyByteArray_AS_STRING empty size) -∗
    reads_size P (call_ptr size p) n -∗
    reads_ptr (P ∗ array_route p q n k empty) (call_ptr api p) k.
  Proof.
    iIntros "#Hfn #Hread !>" (Φ) "[HP Hroute] Hnext".
    iApply (wp_one_local "op" "self" with "Hfn"); [done|done|done|].
    iIntros (a tmp Ha) "Ha Htmp".
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    bytearray_jump. wps_bind. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wps_store _ _ _ PtrOp with "Htmp"); [apply val_of_loc_n_length|].
    iIntros (Htmp) "Htmp". wps_bind.
    iPoseProof (read_size_call tmp p _ _ _ Htmp with "Hread") as "#Hcall".
    iApply ("Hcall" with "[$Htmp $HP]"). iIntros (v Hv) "[Htmp HP]".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply wps_if; first exact Hv. rewrite /array_route. case_decide.
    - subst n. iDestruct "Hroute" as %->. bytearray_jump. bytearray_jump.
      iApply wps_return. iPoseProof (forget_pointer _ _ Htmp with "Htmp") as "Htmp".
      iFrame "Ha Htmp". by iApply ("Hnext" with "[$HP]").
    - rewrite bool_decide_true; last done. bytearray_jump. wps_bind.
      iPoseProof (read_array_start tmp p q k Htmp) as "#Hstart".
      iApply ("Hstart" with "[$Htmp $Hroute]"). iIntros "[Htmp Hroute]".
      iApply wps_return. iPoseProof (forget_pointer _ _ Htmp with "Htmp") as "Htmp".
      iFrame "Ha Htmp". by iApply ("Hnext" with "[$HP $Hroute]").
  Qed.

  Lemma read_bytearray_call a p api k P :
    has_layout_loc a void* ->
    reads_ptr P (call_ptr api p) k -∗
    reads_ptr (a ↦ val_of_loc p ∗ P) (size_call_expr api a) k.
  Proof.
    intros Ha. iIntros "#Hget !>" (Φ) "[Ha HP] Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_local a p Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply ("Hget" with "HP"). iIntros "HP". by iApply ("Hnext" with "[$Ha $HP]").
  Qed.

  Theorem read_PyByteArray_AsString api get empty size p q n k P :
    fntbl_entry api (impl_PyByteArray_AsString get) -∗
    fntbl_entry get (impl_PyByteArray_AS_STRING empty size) -∗
    reads_size P (call_ptr size p) n -∗
    reads_ptr (P ∗ array_route p q n k empty) (call_ptr api p) k.
  Proof.
    iIntros "#Hfn #Hget #Hsize !>" (Φ) "HP Hnext".
    iApply (wp_unary with "Hfn"). iIntros (a blocks Ha) "Ha".
    iPoseProof (read_PyByteArray_AS_STRING _ _ _ _ q _ k with "Hget Hsize") as "#Hptr".
    iPoseProof (read_bytearray_call a p _ _ _ Ha with "Hptr") as "#Hcall".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply ("Hcall" with "[$Ha $HP]"). iIntros "[Ha HP]". iApply wps_return.
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha"). by iApply "Hnext".
  Qed.
End View.
