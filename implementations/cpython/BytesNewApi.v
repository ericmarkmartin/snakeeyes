From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Text Codecs.
Require SnakeEyes.Iris.Codecs.
From SnakeEyes.CAPI Require Import Indexed CString Reference Ssize ObjectCall Codecs.
From SnakeEyes.CPython Require Import ASCIIMask MemCopyModel BytesNewCode BytesNewFrame
  BytesNewCopy BytesNewFinish BytesNew BytesGrowth BytesNewStatics BytesNewEmpty
  BytesNewCharacter BytesNewRegistry.

Local Open Scope Z_scope.

Section Api.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation post := (object_post runtime owned).
  Local Notation copy := (input_call model (CopyBytes Bytes)).

  Definition bytes_copy_code d api :=
    (bytes_constructor token d api ∗ fntbl_entry (bn_copy d) memcpy_body ∗
      fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) ∗
      loc_in_bounds (bn_runtime d) (ly_size struct_runtime))%I.

  Lemma wp_bytes_source d api src v (bs : list byte) w :
    val_to_Z v i64 = Some (Z.of_nat (length bs)) ->
    bytes_copy_code d api -∗ bytes_prepare token model runtime owned d bs w -∗
    src ↦ scan_bytes bs -∗
    WP call_index api src v {{ r, src ↦ scan_bytes bs ∗ post (copy (byte_val <$> bs) w) r }}.
  Proof.
    iIntros (Hv) "([Hfn Hsize] & Hcopy & Hempty & Hrt) Hpaths Hsrc".
    iApply wp_fupd. destruct bs as [|b [|c rest]].
    - iPoseProof (wp_PyBytes_FromStringAndSize_empty _ _ _ _ Hv
        with "Hfn Hempty Hrt") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "->". iFrame "Hsrc".
      iMod "Hpaths". iModIntro. by iApply bytes_published_post.
    - iPoseProof (wp_PyBytes_FromStringAndSize_char d api src 1%Qp v b Hv
        with "Hfn Hrt Hsrc") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> $]".
      iMod "Hpaths". iModIntro. by iApply bytes_published_post.
    - iDestruct "Hpaths" as "(Hbounds & %refs & Htype & Hpaths)".
      iPoseProof (wp_PyBytes_FromStringAndSize_regular token d api src 1%Qp v _
        (Some (b :: c :: rest)) refs _ _ Hv ltac:(simpl; lia) ltac:(discriminate)
        with "Hfn Hcopy Hsize Hbounds Htype Hpaths [$Hsrc]") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "[[_ $] [[%Hr Hfail]|Hfresh]]".
      + iDestruct "Hfail" as "[Hreject Htype]". iMod ("Hreject" with "Htype") as "Hout".
        iModIntro. by iApply bytes_rejected_post.
      + iDestruct "Hfresh" as (p [-> Hnz]) "(_ & Hrecord & Hpayload & Htype & Hinstall)".
        iMod ("Hinstall" with "Hrecord Hpayload Htype") as "Hout".
        iModIntro. by iApply bytes_published_post.
  Qed.

  Theorem wp_PyBytes_FromStringAndSize d api :
    bytes_copy_code d api -∗ bytes_registry token model runtime owned d -∗
    sized_input_spec model runtime owned (CopyBytes Bytes) api.
  Proof.
    iIntros "#Hcode #Hregistry !>" (src v data w Hv) "Hsrc Hw".
    rewrite -object_resources_equiv /=.
    iDestruct "Hsrc" as (bs [Hnz <-]) "Hsrc".
    rewrite /index_value /character_count length_fmap in Hv.
    iPoseProof ("Hregistry" $! bs w with "[] Hw") as "Hpaths".
    { iPureIntro. by eapply val_to_Z_in_range. }
    iPoseProof (wp_bytes_source _ _ _ _ _ _ Hv with "Hcode Hpaths Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hsrc $]". iExists bs. by iFrame.
  Qed.
End Api.
