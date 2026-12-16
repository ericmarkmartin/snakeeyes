From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import SequenceCheck UnicodeState UnicodeFlags UnicodeClass
  UnicodeMaximum UnicodeExtent UnicodeRecord UnicodeData UnicodeEmpty UnicodeNewFrame
  UnicodeReserve UnicodeJoinFrame UnicodeJoinProbe UnicodeJoinAllocate UnicodeJoinSource
  UnicodeCloneMove UnicodeCloneStorage UnicodeClone UnicodeCloneAllocate
  UnicodeFromObject UnicodeFromSubtype.
Require SnakeEyes.Examples.Text.Code.
Require SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.

  Definition clone_blank z bits :=
    (⌜flag_bit bits 5 = 1 ∧ flag_bit bits 6 = 1⌝ ∗
      loc_in_bounds z (new_extent CompactASCII) ∗ state_byte z bits)%I.

  Lemma clone_blank_result new api rt c :
    fntbl_entry api (new_body new) -∗
    fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    loc_in_bounds (empty_unicode rt) (new_extent CompactASCII) -∗
    uj_allocate api 0 c False (λ q, ⌜q = empty_unicode rt⌝)%I.
  Proof.
    iIntros "Hnew Hempty Hruntime #Hz". iIntros (v u Hv Hu).
    iPoseProof (wp_new_empty _ _ _ _ _ _ Hv Hu with "Hnew Hempty Hruntime") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r ->).
    iDestruct (loc_in_bounds_has_alloc_id with "Hz") as %[i Hi].
    iRight. iExists (empty_unicode rt). iSplit.
    { iPureIntro. split; first done. intros Hnull. by rewrite Hnull in Hi. }
    iSplit; last done. iApply wp_if_precond_alloc. iApply (loc_in_bounds_shorten with "Hz"). lia.
  Qed.

  (* The empty subtype still enters memcpy. Its original header can
     have a different width than the compact ASCII singleton returned
     by PyUnicode_New. Both addresses are valid at the zero extent. *)
  Lemma clone_zero f links p z x bits :
    ui_length x = 0 ->
    clone_access f links x -∗ data_entries (clone_data f) links (CompactData true) -∗
    uj_source p x -∗ clone_blank z bits -∗
    clone_move f p z (ui_length x) (ui_class x) (uj_source p x ∗ clone_blank z bits).
  Proof.
    iIntros (Hn) "Hcode Hdata Hsrc (%Hflags & #Hz & Hstate)".
    iAssert (⌜length ([] : val) = length (ui_bytes x)⌝)%I as %Hsize.
    { iDestruct "Hsrc" as "[%Hshape _]". have [_ [_ Hlen]] := Hshape.
      iPureIntro. by rewrite Hlen /payload_bytes Hn Z.mul_0_r. }
    have Hlimit : ui_length x ≤ allocation_limit (ui_class x).
    { rewrite Hn. by destruct (ui_class x). }
    iPoseProof (uj_data _ _ z bits (CompactData true) with "Hdata") as "#Hread".
    iPoseProof (new_start_bound _ _ with "Hz") as "#Hstart".
    iApply (clone_into f links p z x _ [] _ _ Hlimit Hsize
      with "Hcode Hread Hsrc [$Hstate] []").
    - by iFrame "Hstart".
    - by rewrite heap_mapsto_nil.
    - iIntros "Hsrc [Hstate _] _". by iFrame "Hz ∗".
  Qed.

  Lemma clone_empty e f ascii links new rt p x bits :
    ui_length x = 0 ->
    clone_entries e f ascii links x (CompactData true) -∗
    fntbl_entry (uj_new e) (new_body new) -∗
    fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uj_source p x -∗ clone_blank (empty_unicode rt) bits -∗
    clone_work e f p (λ r, ⌜r = val_of_loc (empty_unicode rt)⌝ ∗
      uj_source p x ∗ clone_blank (empty_unicode rt) bits)%I.
  Proof.
    iIntros (Hn) "Hcode Hnew Hempty Hruntime Hsrc (%Hflags & #Hz & Hstate)".
    iPoseProof (clone_blank_result _ _ _ (ui_class x) with "Hnew Hempty Hruntime Hz") as "Hmake".
    iEval (rewrite -Hn) in "Hmake".
    iApply (clone_plan with "Hcode Hsrc Hmake"). iSplit; first by iIntros "_ []".
    iIntros (z) "Haccess Hdata Hsrc ->".
    iPoseProof (clone_zero _ _ _ _ _ _ Hn with "Haccess Hdata Hsrc [$Hz $Hstate]") as "Hrun";
      first done.
    by iApply (clone_move_frame _ _ _ _ _
      (⌜val_of_loc (empty_unicode rt) = val_of_loc (empty_unicode rt)⌝)%I with "[] Hrun").
  Qed.

  Theorem wp_client_subtype_empty client e f g new rt ascii links
      p (tp : loc) flags uflags x bits :
    tp.2 ≠ (uf_type f).2 -> feature flags (1 ≪ 28) = true -> ui_length x = 0 ->
    fntbl_entry client (Code.impl_client_from_object (uc_from e)) -∗
    uf_subtype_entries e f g -∗ clone_entries (uc_common e) g ascii links x (CompactData true) -∗
    fntbl_entry (uj_new (uc_common e)) (new_body new) -∗
    fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uf_types p tp (uf_type f) flags uflags -∗ uj_source p x -∗
    clone_blank (empty_unicode rt) bits -∗
    WP call_ptr client p {{ r, uf_types p tp (uf_type f) flags uflags ∗
      ⌜r = val_of_loc (empty_unicode rt)⌝ ∗ uj_source p x ∗ clone_blank (empty_unicode rt) bits }}.
  Proof.
    iIntros (Hsub Hflag Hn) "Hclient Hapi Hcopy Hnew Hempty Hrt Htypes Hsrc Hblank".
    iApply (wp_client_from_subtype _ _ _ _ _ _ _ _ _ Hsub Hflag with "Hclient Hapi Htypes").
    by iApply (clone_empty _ _ _ _ _ _ _ _ _ Hn with "Hcopy Hnew Hempty Hrt Hsrc Hblank").
  Qed.
End Empty.
