From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells ReferenceWrappers UCS4Widen
  BytesWriterCode BytesWriterRow BytesWriterDrop BytesWriterFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_prepare_return e a b c d wr v total Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    loc_in_bounds wr 552 -∗ a ↦ val_of_loc wr -∗ b ↦ v -∗
    c ↦|it_layout i64| -∗ integer_field d i64 total -∗ prepare_resized wr total Φ v -∗
    WPs Goto "#3" {{ prepare_blocks e a b c d, prepare_post a b c d Φ }}.
  Proof.
    iIntros (Ha Hb) "#Hbound Ha Hb Hc Hd (%p & %Hv & Hmin & Hnext)".
    iPoseProof (read_local_member a wr struct_bytes_writer "min_size" Ha
      ltac:(by eexists) with "Hbound") as "#Hfield".
    writer_jump. wps_bind. iApply (wp_read_integer with "Hd"). iIntros (u Hu) "Hd".
    wps_bind. iApply ("Hfield" with "Ha"). iIntros "Ha".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hu with "Hmin"). iIntros "Hmin".
    wps_bind. iApply (wp_reference_load _ _ _ _ Hb Hv with "Hb"). iIntros "Hb".
    iApply wps_return. rewrite /prepare_post.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_reference _ _ _ Hb Hv with "Hb") as "Hb".
    iPoseProof (forget_integer with "Hd") as "Hd". iFrame. by iApply "Hnext".
  Qed.

  Lemma wps_prepare_resize e a b c d wr p total Φ :
    has_layout_loc a void* -> loc_in_bounds wr 552 -∗
    a ↦ val_of_loc wr -∗ pointer_word b p -∗
    c ↦|it_layout i64| -∗ integer_field d i64 total -∗
    (∀ v, ⌜val_to_Z v i64 = Some total⌝ -∗
      WP prepare_call (pe_resize e) wr p v {{ prepare_resized wr total Φ }}) -∗
    WPs Goto "#4" {{ prepare_blocks e a b c d, prepare_post a b c d Φ }}.
  Proof.
    iIntros (Ha) "#Hbound Ha Hb Hc Hd Hcall".
    writer_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_read_integer with "Hd"). iIntros (v Hv) "Hd".
    iApply (wp_wand with "(Hcall [//])"). iIntros (u) "(%q & %Hu & Hmin & Hnext)".
    iPoseProof (forget_word with "Hb") as "Hb".
    iApply (wps_store _ _ _ PtrOp with "Hb"); first exact (val_to_loc_length u (ex_intro _ _ Hu)).
    iIntros (Hb) "Hb".
    iApply (wps_prepare_return _ _ _ _ _ _ _ _ _ Ha Hb with "Hbound Ha Hb Hc Hd [Hmin Hnext]").
    iExists q. by iFrame.
  Qed.

  Lemma wps_prepare_overflow e a b c d wr p n Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc wr -∗ pointer_word b p -∗ integer_field c i64 n -∗ d ↦|it_layout i64| -∗
    WP Call (Val (pe_nomem e)) [] {{ _, WP call_ptr (pe_drop e) wr {{ _, Φ (val_of_loc NULL_loc) }} }} -∗
    WPs Goto "#6" {{ prepare_blocks e a b c d, prepare_post a b c d Φ }}.
  Proof.
    iIntros (Ha) "Ha Hb Hc Hd Hnomem".
    writer_jump. wps_bind. iApply (wp_wand with "Hnomem"). iIntros (v) "Hdrop".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. rewrite /prepare_post.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_word with "Hb") as "Hb".
    iPoseProof (forget_integer with "Hc") as "Hc". by iFrame.
  Qed.
End Finish.
