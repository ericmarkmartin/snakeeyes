From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Text Codecs.
Require SnakeEyes.Iris.Codecs.
From SnakeEyes.CAPI Require Import Indexed CString Reference Ssize ObjectCall Codecs.
From SnakeEyes.CPython Require Import ASCIIMask MemCopyModel ByteArrayNewFrame
  ByteArrayNewStorage ByteArrayNewRow ByteArrayNew ByteArrayNewHeader ByteArrayNewResults.

Local Open Scope Z_scope.

Section Api.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation post := (object_post runtime owned).
  Local Notation copy := (input_call model (CopyBytes ByteArray)).
  Implicit Types (bs : list byte) (w : W).

  Definition array_published bs w (p : loc) :=
    (|==> ∃ x after, ⌜p.2 ≠ 0 ∧
      copy_effect model ByteArray (byte_val <$> bs) w (Returned x) after ∧
      buffer model ByteArray after x = Some (byte_val <$> bs)⌝ ∗
      owned p x ∗ runtime after None)%I.

  Definition array_rejected bs w :=
    (|==> ∃ err after, ⌜copy_effect model ByteArray (byte_val <$> bs) w (Raised err) after⌝ ∗
      runtime after (Some err))%I.

  (* Even empty bytearrays have an allocated header. Successful
     publication takes both this header and the completed payload.
     No singleton or character lookup is required. *)
  Definition array_registry e :=
    (□ ∀ bs w, ⌜Z.of_nat (length bs) ∈ i64⌝ -∗ runtime w None -∗
      array_services token e (length bs) (Some bs)
        (array_rejected bs w) (array_published bs w))%I.

  Lemma wp_array_source e api src v bs w :
    val_to_Z v i64 = Some (Z.of_nat (length bs)) ->
    array_constructor token e api (Some bs) -∗ array_header_entries token e -∗
    array_registry e -∗ src ↦ scan_bytes bs -∗ runtime w None -∗
    WP call_index api src v {{ r, src ↦ scan_bytes bs ∗ post (copy (byte_val <$> bs) w) r }}.
  Proof.
    iIntros (Hv) "Hcode Hnew #Hregistry Hsrc Hw".
    iPoseProof ("Hregistry" $! bs w with "[] Hw") as "Hpaths".
    { iPureIntro. by eapply val_to_Z_in_range. }
    iPoseProof (prepare_array with "Hpaths") as "Hpaths".
    iApply wp_fupd.
    iPoseProof (wp_PyByteArray_FromStringAndSize token e api src 1%Qp v _ (Some bs) _ Hv
      with "Hcode Hnew [$Hsrc] Hpaths") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "[[_ $] [[%Hr Hfail]|Hfresh]]".
    - iMod "Hfail" as (err after Heffect) "Hrt". iModIntro.
      iExists (Raised err), after. iSplit; first done. by iFrame.
    - iDestruct "Hfresh" as (p [-> Hnz]) "[_ Hpublish]".
      iMod "Hpublish" as (x after [Hp [Heffect Hbs]]) "[Howned Hrt]". iModIntro.
      iExists (Returned x), after. iSplit; first done. iFrame "Hrt".
      iExists p. iFrame "Howned". by rewrite val_to_of_loc.
  Qed.

  Theorem wp_array_copy_api e api :
    (∀ bs, array_constructor token e api (Some bs)) -∗ array_header_entries token e -∗
    array_registry e -∗ sized_input_spec model runtime owned (CopyBytes ByteArray) api.
  Proof.
    iIntros "#Hcode #Hnew #Hregistry !>" (src v data w Hv) "Hsrc Hw".
    rewrite -object_resources_equiv /=.
    iDestruct "Hsrc" as (bs [Hnz <-]) "Hsrc".
    rewrite /index_value /character_count length_fmap in Hv.
    iPoseProof ("Hcode" $! bs) as "Hlocal".
    iPoseProof (wp_array_source _ _ _ _ _ _ Hv with "Hlocal Hnew Hregistry Hsrc Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hsrc $]". iExists bs. by iFrame.
  Qed.
End Api.
