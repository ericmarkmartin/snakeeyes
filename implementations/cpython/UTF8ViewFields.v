From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack.
From SnakeEyes.CPython Require Import Fields ReserveCells ReserveFields IntegerCell
  IndexedFrame UnicodeRecord UTF8ViewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma utf8_offsets p :
  (p at{struct_unicode_compact}ₗ "utf8") = p +ₗ 48 ∧
  (p at{struct_unicode_compact}ₗ "utf8_length") = p +ₗ 40 ∧
  (p at{struct_unicode_ascii}ₗ "length") = p +ₗ 16 ∧
  ly_size struct_unicode_compact = 56%nat ∧ ly_size struct_unicode_ascii = 40%nat.
Proof. done. Qed.

Section Fields.
  Context `{!refinedcG Σ}.

  Definition view_cache p k size :=
    (loc_in_bounds p 56 ∗ integer_field (p +ₗ 40) i64 size ∗ pointer_word (p +ₗ 48) k)%I.

  Lemma view_cache_empty p :
    loc_in_bounds p 56 ∗ clear_cache p ⊣⊢ view_cache p NULL_loc 0.
  Proof. done. Qed.

  Lemma read_view_member a p name :
    has_layout_loc a void* -> is_Some (index_of (sl_members struct_unicode_compact) name) ->
    loc_in_bounds p 56 -∗
    reads_ptr (a ↦ val_of_loc p)
      ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at{struct_unicode_compact} name)%E
      (p at{struct_unicode_compact}ₗ name).
  Proof.
    iIntros (Ha Hname) "#Hb".
    iPoseProof (read_local a p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    by iApply (read_embedded _ _ _ _ _ Hname with "Hb Hcast").
  Qed.

  Theorem wp__PyUnicode_UTF8 api p k :
    fntbl_entry api impl__PyUnicode_UTF8 -∗
    loc_in_bounds p 56 -∗ pointer_word (p +ₗ 48) k -∗
    WP call_ptr api p {{ r, ⌜r = val_of_loc k⌝ ∗ pointer_word (p +ₗ 48) k }}.
  Proof.
    iIntros "Hfn #Hb Hptr".
    iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iPoseProof (read_view_member _ _ "utf8" Ha ltac:(by eexists) with "Hb") as "#Hread".
    iPoseProof (read_word _ _ _ k with "Hread") as "#Hword".
    iApply ("Hword" with "[$Ha Hptr]"); first done. iIntros "[Ha Hptr]".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply wps_return. iFrame. done.
  Qed.

  Theorem wp_PyUnicode_SET_UTF8 api p k :
    fntbl_entry api impl_PyUnicode_SET_UTF8 -∗
    loc_in_bounds p 56 -∗ (p +ₗ 48) ↦|void*| -∗
    WP call_pair api p k {{ r, ⌜r = VOID⌝ ∗ pointer_word (p +ₗ 48) k }}.
  Proof.
    iIntros "Hfn #Hb Hptr".
    iApply (wp_pair_frame _ "op" "utf8" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Harg Hlocals". indexed_jump.
    iPoseProof (read_view_member _ _ "utf8" Ha ltac:(by eexists) with "Hb") as "#Hread".
    wps_bind. iApply (wp_ptr_local _ _ _ Hb with "Harg"). iIntros "Harg".
    iApply (wps_word with "Hread Ha Hptr"). iIntros "Ha Hptr".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hb with "Harg") as "Harg".
    iApply wps_return. rewrite /pair_post. iFrame. done.
  Qed.

  Theorem wp_PyUnicode_SET_UTF8_LENGTH api p v size :
    val_to_Z v i64 = Some size ->
    fntbl_entry api impl_PyUnicode_SET_UTF8_LENGTH -∗
    loc_in_bounds p 56 -∗ (p +ₗ 40) ↦|it_layout i64| -∗
    WP call_index api p v {{ r, ⌜r = VOID⌝ ∗ integer_field (p +ₗ 40) i64 size }}.
  Proof.
    iIntros (Hv) "Hfn #Hb Hsize".
    iApply (wp_indexed_frame impl_PyUnicode_SET_UTF8_LENGTH "op" "length" _ _ _ _ _ ltac:(done) ltac:(done) Hv with "Hfn").
    iIntros (a b locals Ha Hb) "Ha Harg Hlocals". indexed_jump.
    iPoseProof (read_view_member _ _ "utf8_length" Ha ltac:(by eexists) with "Hb") as "#Hread".
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hb Hv with "Harg"). iIntros "Harg".
    wps_bind. iApply ("Hread" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hsize"). iIntros "Hsize".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hv with "Harg") as "Harg".
    iApply wps_return. rewrite /indexed_post. by iFrame.
  Qed.
End Fields.
