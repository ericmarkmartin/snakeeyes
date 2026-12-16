From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields UnicodeDataCode UnicodeInline.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition unicode_storage p := p at{struct_unicode_object}ₗ "data".

Lemma unicode_object_layout :
  ly_size struct_unicode_object = 64%nat ∧
  ly_size struct_unicode_storage = 8%nat ∧
  offset_of (sl_members struct_unicode_object) "data" = Some 56%nat ∧
  offset_of (sl_members struct_unicode_storage) "any" = Some 0%nat.
Proof. done. Qed.

Lemma storage_offset p : unicode_storage p = p +ₗ 56.
Proof. done. Qed.

Lemma any_offset p : (unicode_storage p at{struct_unicode_storage}ₗ "any") = p +ₗ 56.
Proof. change (unicode_storage p +ₗ 0 = p +ₗ 56). by rewrite shift_loc_0 storage_offset. Qed.

Section Indirect.
  Context `{!refinedcG Σ}.

  (* The original union member data.any is the only field read from
     the noncompact data area. No ownership of its target is needed. *)
  Definition indirect_slot p dest :=
    (loc_in_bounds p 64 ∗ ptr_field (unicode_storage p) struct_unicode_storage "any" dest)%I.

  Lemma indirect_slot_bytes p dest :
    indirect_slot p dest ⊣⊢ loc_in_bounds p 64 ∗
      ⌜has_layout_loc (p +ₗ 56) void*⌝ ∗ ∃ q, (p +ₗ 56) ↦{q} val_of_loc dest.
  Proof.
    rewrite /indirect_slot /ptr_field any_offset storage_offset.
    iSplit.
    - iIntros "[$ [_ $]]".
    - iIntros "[#Hb $]". iFrame "Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
      all: change (ly_size struct_unicode_storage) with 8%nat; simpl; unfold addr; lia.
  Qed.

  Lemma read_storage a p :
    has_layout_loc a void* -> loc_in_bounds p 64 -∗
    reads_ptr (a ↦ val_of_loc p)
      ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_unicode_object} "data")%E
      (unicode_storage p).
  Proof.
    iIntros (Ha) "#Hb !>". iIntros (Φ) "Ha Hnext".
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_get_member _ _ _ struct_unicode_object "data" with "Hb");
      [apply val_to_of_loc|by eexists|]. iNext. by iApply "Hnext".
  Qed.

  Theorem wp_noncompact_data api p dest :
    fntbl_entry api impl__PyUnicode_NONCOMPACT_DATA -∗ indirect_slot p dest -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc dest⌝ ∗ indirect_slot p dest }}.
  Proof.
    iIntros "#Hfn [#Hb Hslot]".
    iApply (wp_one_local "op" "data" with "Hfn"); [done|done|done|].
    iIntros (a d Ha) "Ha Hd". data_jump. wps_bind.
    iPoseProof (read_storage _ _ Ha with "Hb") as "#Hstorage".
    iPoseProof (read_field _ _ _ struct_unicode_storage "any" dest ltac:(by eexists)
      with "Hstorage") as "#Hread".
    iApply ("Hread" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hd with "Hd") as "Hd".
    rewrite /local_post /indirect_slot. iFrame "Hb". by iFrame.
  Qed.
End Indirect.
