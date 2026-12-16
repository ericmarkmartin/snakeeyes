From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields IntegerCell StoreMember UnicodeNewCode UnicodeClass
  UnicodeNewFrame UnicodeStateStore UnicodeRecord UnicodeNewTrailer.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Initialize.
  Context `{!refinedcG Σ}.

  Lemma wp_call_state_store f p c api (Φ : val -> iProp Σ) :
    has_layout_loc (nu_unicode f) void* ->
    fntbl_entry api impl_snakeeyes_unicode_store -∗
    nu_unicode f ↦ val_of_loc p -∗ integer_field (nu_kind f) i32 (class_kind c) -∗
    integer_field (nu_ascii f) i32 (bool_to_Z (class_ascii c)) -∗
    (p +ₗ 32) ↦|it_layout u8| -∗
    (∀ v, nu_unicode f ↦ val_of_loc p -∗ integer_field (nu_kind f) i32 (class_kind c) -∗
      integer_field (nu_ascii f) i32 (bool_to_Z (class_ascii c)) -∗
      integer_field (p +ₗ 32) u8 (class_state c) -∗ Φ v) -∗
    WP Call (Val api) [@{expr} use{PtrOp} (Val (nu_unicode f));
      use{IntOp i32} (Val (nu_kind f)); use{IntOp i32} (Val (nu_ascii f))] {{ Φ }}.
  Proof.
    iIntros (Hu) "Hfn Hu Hk Ha Hstate Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hu with "Hu"). iIntros "Hu".
    iApply (wp_read_integer with "Hk"). iIntros (k Hk) "Hk".
    iApply (wp_read_integer with "Ha"). iIntros (a Ha) "Ha".
    iPoseProof (wp_snakeeyes_unicode_store _ _ _ _ c Hk Ha with "Hfn Hstate") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hstate".
    by iApply ("Hnext" with "Hu Hk Ha Hstate").
  Qed.

  Theorem wps_new_initialize e f p c n Φ :
    has_layout_loc (nu_obj f) void* -> has_layout_loc (nu_unicode f) void* ->
    has_layout_loc (nu_data f) void* ->
    fntbl_entry (nu_store e) impl_snakeeyes_unicode_store -∗
    nu_max f ↦|it_layout u32| -∗ new_lengths f -∗ new_parameters f c n -∗
    nu_obj f ↦ val_of_loc p -∗ nu_unicode f ↦ val_of_loc p -∗
    nu_data f ↦ val_of_loc (new_start p c) -∗ blank_record p c n -∗
    (initialized_record p c n -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#6" {{ new_blocks e f, new_post f Φ }}.
  Proof.
    iIntros (Ho Hu Hd) "Hfn Hm Hsizes (Hn & Hk & Ha) Ho Hu Hd
      (#Hp & (Hlength & Hhash & Hstate) & Htail) Hnext".
    iAssert (loc_in_bounds p 40) as "#Hbase".
    { iApply (loc_in_bounds_shorten with "Hp"). destruct c; first [apply Nat.le_refl | change (40 ≤ 56)%nat; lia]. }
    iPoseProof (read_local (nu_unicode f) p Hu) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    new_jump. wps_bind. iApply (wp_read_integer with "Hn"). iIntros (size Hsize) "Hn".
    iApply (wps_integer_member struct_new_ascii "length" (p +ₗ 16) i64 n
      with "Hcast Hbase Hu Hlength"); [by eexists|done|done|].
    iIntros "Hu Hlength". wps_bind. iApply wp_operand.
    iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iApply (wps_integer_member struct_new_ascii "hash" (p +ₗ 24) i64 (-1)
      with "Hcast Hbase Hu Hhash"); [by eexists|done|done|].
    iIntros "Hu Hhash". wps_bind.
    iApply (wp_call_state_store _ _ c _ _ Hu with "Hfn Hu Hk Ha Hstate").
    iIntros (v) "Hu Hk Ha Hstate".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_new_trailer _ _ _ c n _ Hu Hd with "Hp Hu Hd [$Hn $Hk $Ha] Htail").
    iIntros "Hu Hd Hvals Htail". new_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
    iDestruct (forget_pointer _ _ Ho with "Ho") as "Ho".
    iDestruct (forget_pointer _ _ Hu with "Hu") as "Hu".
    iDestruct (forget_pointer _ _ Hd with "Hd") as "Hd".
    iApply wps_return. iSplitL "Hm Hsizes Hvals Ho Hu Hd"; first by iFrame.
    iApply "Hnext". by iFrame "Hp ∗".
  Qed.
End Initialize.
