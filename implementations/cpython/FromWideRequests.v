From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text WideText.
From SnakeEyes.CAPI Require Import Reference WideText.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeCharCode UnicodeEmpty CharAddress CharCache
  CachedText CreatedText UnicodeUnit UnicodeData UnicodeResult UCS4Widen MemCopyModel
  DiagnosticCall FromWideWord FromWideScanFrame FromWideScanBranch FromWideScanLoop
  FromWideEntry FromWideShortcut FromWideClass FromWideFill FromWideStorage.

Local Open Scope Z_scope.

Section Construction.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : wide_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation tm := (strings model).
  Local Notation post := (object_post runtime owned).

  Definition fw_cache_entries e rt :=
    (fntbl_entry (fw_empty e) (impl_unicode_get_empty rt) ∗
      fntbl_entry (fw_latin e) (impl_get_latin1_char rt) ∗
      loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime))%I.

  Definition fw_writers e links l :=
    (result_entries e l ∗ fntbl_entry (fw_memcpy e) memcpy_body ∗
      data_entries (fw_data e) links (CompactData true))%I.

  Lemma fw_writer_for e links l s : fw_writers e links l -∗ fw_writer e links l s.
  Proof.
    iIntros "($ & Hlib & Hdata)". iSplitL "Hlib".
    - rewrite /fw_library. by destruct (fw_width s).
    - rewrite /fw_path. by destruct (UnicodeClass.class_ascii (fw_class s)).
  Qed.

  Definition fw_allocator e :=
    (□ ∀ s w, ⌜fw_regular s ∧ valid_text s⌝ -∗ runtime w None -∗
      fw_supply e s (unavailable_text tm runtime s w) (created_text tm runtime owned s w))%I.

  Definition fw_error why w :=
    (∃ err after, ⌜fail model why w err after⌝ ∗ runtime after (Some err))%I.

  Definition fw_internal e :=
    (□ ∀ w, runtime w None -∗
      WP internal_error (fw_bad e) (fw_file e) (i2v 2012 i32)
      {{ _, fw_error BadArgument w }})%I.

  Definition fw_outside e :=
    (□ ∀ c w, ⌜c ∈ i32 ∧ ¬codepoint c⌝ -∗ runtime w None -∗
      fw_range e c (fw_error InvalidRange w))%I.

  Lemma fw_error_post why w :
    fw_error why w -∗ post (WideText.failed model why w) (val_of_loc NULL_loc).
  Proof.
    iDestruct 1 as (err after Hstep) "Hw". iExists (Raised err), after.
    iSplit; first by iPureIntro; exists err. iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.

  Lemma wp_fw_empty e rt w :
    fw_cache_entries e rt -∗ text_cache tm runtime owned rt -∗ runtime w None -∗
    WP Call (Val (fw_empty e)) [] {{ post (build tm [] w) }}.
  Proof.
    iIntros "(Hfn & _ & Hrt) Hcache Hw".
    iPoseProof (wp_unicode_get_empty with "Hfn Hrt") as "Hcall".
    iPoseProof (wp_cached_text _ _ _ _ _ _ _ _ (CacheEmpty rt) with "Hcache Hw Hcall") as "Hout".
    iApply (wp_wand with "Hout"). iIntros (v) "(%x & [_ %Hbuild] & Hout)".
    iExists (Returned x), w. by iFrame.
  Qed.

  Lemma wp_fw_latin e rt c w :
    c ∈ u8 -> fw_cache_entries e rt -∗ text_cache tm runtime owned rt -∗ runtime w None -∗
    WP Call (Val (fw_latin e)) [Val (i2v c u8)] {{ post (build tm [c] w) }}.
  Proof.
    iIntros (Hc) "(_ & Hfn & Hrt) Hcache Hw".
    have Hv := val_to_of_Z _ _ _ _ (unit_encoded _ _ Hc).
    have Hsmall : 0 ≤ c < 256 by change (0 ≤ c ≤ 255) in Hc; lia.
    iPoseProof (wp_get_latin1_char _ _ _ _ Hv with "Hfn Hrt") as "Hcall".
    iPoseProof (wp_cached_text _ _ _ _ _ _ _ _ (CacheByte rt c Hsmall)
      with "Hcache Hw Hcall") as "Hout".
    iApply (wp_wand with "Hout"). iIntros (v) "(%x & [_ %Hbuild] & Hout)".
    iExists (Returned x), w. by iFrame.
  Qed.

  Definition fw_services e links l :=
    (fw_cache_entries e (fr_runtime l) ∗ fw_writers e links l ∗
      text_cache tm runtime owned (fr_runtime l) ∗ fw_allocator e ∗
      fw_internal e ∗ fw_outside e)%I.

  Lemma fw_requested e links l r p s w :
    has_layout_loc p (it_layout i32) -> Forall (λ c, c ∈ i32) s ->
    fw_services e links l -∗ runtime w None -∗
    fw_request e r p s (post (from_text model s w)).
  Proof.
    iIntros (Hp Hfit) "(Hcached & Hwrite & Hcache & #Hnew & _ & #Hbad) Hw".
    rewrite /fw_request /from_text. destruct s as [|c rest].
    - by iApply (wp_fw_empty with "Hcached Hcache Hw").
    - inversion Hfit as [|? ? Hc _]; subst.
      destruct (fw_hit c rest) eqn:Hhit.
      + have [-> [Hu Hvalid]] := fw_hit_ok _ _ Hc Hhit.
        have Htext : forallb is_codepoint [c] = true by apply all_codepoints; constructor.
        rewrite Htext. by iApply (wp_fw_latin _ _ _ _ Hu with "Hcached Hcache Hw").
      + destruct (wide_first_bad (c :: rest)) as [bad|] eqn:Hbad.
        * have [Hin Hinvalid] := wide_bad_member _ _ Hbad.
          have Htext : forallb is_codepoint (c :: rest) = false.
          { destruct (forallb is_codepoint (c :: rest)) eqn:Htest; last done.
            apply all_codepoints, wide_no_bad in Htest. congruence. }
          rewrite Htext. apply List.Forall_forall with (x := bad) in Hfit; last done.
          iPoseProof ("Hbad" $! bad w with "[] Hw") as "Hrange"; first done.
          iApply (fw_checked_wand e (Some bad) with "Hrange"). iApply fw_error_post.
        * have Hvalid := proj1 (wide_no_bad _) Hbad.
          have Hreg : fw_regular (c :: rest) by done.
          rewrite (proj2 (all_codepoints _) Hvalid).
          iPoseProof (fw_writer_for _ _ _ (c :: rest) with "Hwrite") as "Hwriter".
          iPoseProof ("Hnew" $! (c :: rest) w with "[] Hw") as "Hsupply"; first done.
          iApply (fw_build_from _ _ _ _ _ _ _ _ _ Hreg Hvalid Hp with "Hwriter Hsupply [] []").
          -- iApply unavailable_text_post.
          -- iIntros (h). iApply created_text_post.
  Qed.
End Construction.
