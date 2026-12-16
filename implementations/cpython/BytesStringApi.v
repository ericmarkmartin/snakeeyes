From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Result Text Codecs.
Require SnakeEyes.Iris.Codecs.
From SnakeEyes.CAPI Require Import Unary CString Reference StringBuffers ObjectCall Codecs.
From SnakeEyes.CPython Require Import UnicodeSized UnicodeInput BytesNewFrame BytesNewRow
  BytesNewAllocate BytesNewRegistry BytesViewRow CStringLength BytesStringCode
  BytesStringFrame BytesStringScan BytesStringStatics BytesStringAllocate.

Local Open Scope Z_scope.

Section Api.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation post := (object_post runtime owned).
  Local Notation copy := (input_call model (CopyBytes Bytes)).
  Local Notation prepared := (bytes_prepare token model runtime owned).
  Local Notation rejected := (bytes_rejected model runtime).

  Definition bytes_string_entries d api scan :=
    (fntbl_entry api (bytes_string_body d scan) ∗ strlen_bytes scan ∗
      fntbl_entry (bn_empty d) (impl_bytes_get_empty (bn_runtime d)) ∗
      loc_in_bounds (bn_runtime d) (ly_size struct_runtime) ∗ bytes_string_storage token d)%I.

  Definition bytes_string_paths d bs w :=
    (if bool_decide (Z.of_nat (length bs) > bytes_limit) then
       WP text_set (bn_set d) (bn_overflow d) (bn_overflow_msg d) {{ _, rejected bs w }}
     else prepared d bs w)%I.

  Definition bytes_string_registry d :=
    (□ ∀ bs w, ⌜byte0 ∉ bs ∧ Z.of_nat (length bs) ∈ u64⌝ -∗
      runtime w None -∗ bytes_string_paths d bs w)%I.

  (* Registration on the in-range paths is shared with the sized
     constructor. strlen can also return a value above PY_SSIZE_T_MAX. *)
  Lemma bytes_string_registry_split d :
    bytes_registry token model runtime owned d -∗
    (□ ∀ bs w, ⌜byte0 ∉ bs ∧ Z.of_nat (length bs) ∈ u64 ∧ Z.of_nat (length bs) > bytes_limit⌝ -∗
      runtime w None -∗ WP text_set (bn_set d) (bn_overflow d) (bn_overflow_msg d)
        {{ _, rejected bs w }}) -∗ bytes_string_registry d.
  Proof.
    iIntros "#Hreg #Hlarge !>" (bs w [Hno Hsize]) "Hw".
    rewrite /bytes_string_paths. case_bool_decide as Hlimit.
    - by iApply ("Hlarge" with "[] Hw").
    - iApply ("Hreg" with "[] Hw"). iPureIntro.
      change (¬ Z.of_nat (length bs) > 9223372036854775807 - 33) in Hlimit.
      change (-2^63 ≤ Z.of_nat (length bs) ≤ 2^63-1). lia.
  Qed.

  Lemma wp_bytes_string_source d api scan src q bs w :
    byte0 ∉ bs ->
    bytes_string_entries d api scan -∗ bytes_string_paths d bs w -∗ src ↦{q} terminated bs -∗
    WP call_ptr api src {{ r, src ↦{q} terminated bs ∗ post (copy (byte_val <$> bs) w) r }}.
  Proof.
    iIntros (Hno) "(Hfn & Hscan & Hempty & Hrt & Hstorage) Hpaths Hsrc".
    rewrite /bytes_string_paths. case_bool_decide as Hlimit.
    { iPoseProof (wp_PyBytes_FromString_overflow _ _ _ _ _ _ _ Hno Hlimit
        with "Hfn Hscan Hsrc Hpaths") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "(-> & $ & Herr)".
      by iApply (bytes_rejected_post with "Herr"); apply val_to_of_loc. }
    iApply wp_fupd. destruct bs as [|b [|c rest]].
    - iPoseProof (wp_PyBytes_FromString_empty with "Hfn Hscan Hempty Hrt Hsrc") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> $]". iMod "Hpaths".
      iModIntro. by iApply bytes_published_post.
    - iPoseProof (wp_PyBytes_FromString_char with "Hfn Hscan Hrt Hsrc") as "Hcall"; first set_solver.
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> $]". iMod "Hpaths".
      iModIntro. by iApply bytes_published_post.
    - iDestruct "Hpaths" as "(Hbound & %refs & Htype & Hpaths)".
      iEval (rewrite /bytes_paths (bool_decide_false _ Hlimit)) in "Hpaths".
      iPoseProof (wp_PyBytes_FromString_regular token d api scan src q _ refs _ _
        Hno ltac:(simpl; lia) ltac:(lia) with "Hfn Hscan Hstorage Hbound Htype Hpaths Hsrc") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[$ [[%Hr Hfail]|Hfresh]]".
      + iDestruct "Hfail" as "[Hreject Htype]". iMod ("Hreject" with "Htype") as "Hout".
        iModIntro. by iApply bytes_rejected_post.
      + iDestruct "Hfresh" as (p [-> Hnz]) "(_ & Hloaded & Htype & Hinstall)".
        iEval (rewrite -bytes_load_record) in "Hloaded".
        iDestruct "Hloaded" as "[Hrecord Hdata]".
        iMod ("Hinstall" with "Hrecord Hdata Htype") as "Hout".
        iModIntro. by iApply bytes_published_post.
  Qed.

  Theorem wp_PyBytes_FromString d api scan :
    bytes_string_entries d api scan -∗ bytes_string_registry d -∗
    unsized_spec model runtime owned (CopyBytes Bytes) api.
  Proof.
    rewrite /unsized_spec /Iris.Codecs.unsized_spec -object_call_equiv.
    iIntros "#Hcode #Hregistry !>" (src data w) "Hsrc Hw".
    iDestruct (cstring_size_t with "Hsrc") as %Hsize.
    iDestruct "Hsrc" as (bs [Hnz [<- Hno]]) "Hsrc".
    rewrite /character_count length_fmap in Hsize.
    iPoseProof ("Hregistry" $! bs w with "[] Hw") as "Hpaths"; first done.
    iPoseProof (wp_bytes_string_source _ _ _ _ 1%Qp _ _ Hno
      with "Hcode Hpaths Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hsrc $]". iExists bs. by iFrame.
  Qed.
End Api.
