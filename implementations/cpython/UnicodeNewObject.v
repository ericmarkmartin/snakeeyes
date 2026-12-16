From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Binary.
From SnakeEyes.CPython Require Import IntegerCell UnicodeNewCode UnicodeClass UnicodeNewFrame
  UnicodeInline UnicodeRecord UnicodeInitialize.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Object.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_new_start e f p ascii Ψ :
    has_layout_loc (nu_obj f) void* -> has_layout_loc (nu_unicode f) void* ->
    loc_in_bounds (inline_data p ascii) 0 -∗
    nu_obj f ↦ val_of_loc p -∗ nu_unicode f ↦ val_of_loc p -∗ nu_data f ↦|void*| -∗
    (⌜has_layout_loc (nu_data f) void*⌝ -∗ nu_obj f ↦ val_of_loc p -∗
      nu_unicode f ↦ val_of_loc p -∗ nu_data f ↦ val_of_loc (inline_data p ascii) -∗
      WPs Goto "#6" {{ new_blocks e f, Ψ }}) -∗
    WPs (if ascii then Goto "#14" else Goto "#15") {{ new_blocks e f, Ψ }}.
  Proof.
    iIntros (Ho Hu) "#Hbound Ho Hu Hd Hnext". destruct ascii.
    - new_jump. wps_bind. iApply wp_right_operand. iApply wp_operand.
      iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iApply (wp_ptr_offset _ _ p _ _ 1 with "Hbound"); [apply val_to_of_loc|done|]. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
      iIntros (Hd) "Hd". by iApply ("Hnext" with "[] Ho Hu Hd").
    - new_jump. wps_bind. iApply wp_right_operand.
      iApply (wp_ptr_local _ _ _ Hu with "Hu"). iIntros "Hu".
      iApply (wp_ptr_offset _ _ p _ _ 1 with "Hbound"); [apply val_to_of_loc|done|]. iNext.
      iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
      iIntros (Hd) "Hd". by iApply ("Hnext" with "[] Ho Hu Hd").
  Qed.

  Definition new_object e p c n Φ :=
    (WP call_pair (nu_init e) p (nu_type e) {{ _,
      fntbl_entry (nu_store e) impl_snakeeyes_unicode_store ∗
      blank_record p c n ∗ (initialized_record p c n -∗ Φ (val_of_loc p)) }})%I.

  Theorem wps_new_object e f p c n Φ :
    has_layout_loc (nu_obj f) void* ->
    nu_max f ↦|it_layout u32| -∗ new_lengths f -∗ new_parameters f c n -∗
    nu_obj f ↦ val_of_loc p -∗ nu_unicode f ↦|void*| -∗ nu_data f ↦|void*| -∗
    new_object e p c n Φ -∗
    WPs Goto "#5" {{ new_blocks e f, new_post f Φ }}.
  Proof.
    iIntros (Ho) "Hm Hsizes (Hn & Hk & Ha) Ho Hu Hd Hinit".
    new_jump. wps_bind. rewrite /AddrOf.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho". iApply @wp_value.
    iApply (wp_wand with "Hinit"). iIntros (r) "(Hfn & Hblank & Hnext)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ho with "Ho"). iIntros "Ho".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wps_store _ _ _ PtrOp with "Hu"); first apply val_of_loc_n_length.
    iIntros (Hu) "Hu". iApply (wps_if_flag with "Ha"). iIntros "Ha".
    iAssert (loc_in_bounds (new_start p c) 0) as "#Hbound".
    { iDestruct "Hblank" as "[#Hp _]". by iApply (new_start_bound with "Hp"). }
    iApply (wps_new_start _ _ _ _ _ Ho Hu with "Hbound Ho Hu Hd").
    iIntros (Hd) "Ho Hu Hd".
    by iApply (wps_new_initialize _ _ _ c n _ Ho Hu Hd
      with "Hfn Hm Hsizes [$Hn $Hk $Ha] Ho Hu Hd Hblank Hnext").
  Qed.
End Object.
