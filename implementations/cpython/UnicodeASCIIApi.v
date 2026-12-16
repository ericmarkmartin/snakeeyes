From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UCS4Widen UnicodeClass UnicodeJoinText UnicodeNewFrame
  CachedText UnicodeKindFrame UnicodeSliceBuilders UnicodeSliceLoan UnicodeFromASCII
  UnicodeSpanStorage UnicodeSpanReserve UnicodeSpanCache.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Constructors.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uka_fresh e new links xs Φ :
    uj_fits CompactASCII xs ->
    uk_writes (uka_copy e) (uka_data e) links CompactASCII -∗
    uk_make token (uka_new e) new xs CompactASCII Φ -∗ uka_request e xs Φ.
  Proof.
    iIntros (Hfits) "Hwrite (%R & %K & Hmake & Hpublish)".
    iExists R, (uk_space token new xs CompactASCII K). iFrame "Hmake". iSplit.
    - by iDestruct "Hpublish" as "[$ _]".
    - iDestruct "Hpublish" as "[_ Hpublish]". iIntros (p) "(_ & Howner & HK)".
      iApply (uk_copy_fresh token _ _ _ _ _ _ _ _ Hfits with "Hwrite Howner").
      iIntros "Htext". by iApply ("Hpublish" with "Htext HK").
  Qed.

  Context {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation result := (uk_result model inner owned).

  Definition uk_credit api new c :=
    (□ ∀ xs w, ⌜uj_fits c xs⌝ -∗ ⌜1 < character_count xs⌝ -∗ inner w None -∗
      uk_make token api new xs c (result xs w))%I.

  Definition uka_entries api e links new rt :=
    (fntbl_entry api (uka_body e) ∗
      fntbl_entry (uka_new e) (new_body new) ∗
      fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) ∗
      fntbl_entry (uka_cached e) (UnicodeCharCode.impl_get_latin1_char rt) ∗
      loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) ∗
      uk_writes (uka_copy e) (uka_data e) links CompactASCII)%I.

  Lemma uka_prepare api e links new rt xs w :
    uj_fits CompactASCII xs ->
    uka_entries api e links new rt -∗ text_cache model inner owned rt -∗
    uk_empty_loan inner rt -∗ uk_credit (uka_new e) new CompactASCII -∗
    inner w None -∗ uka_work e xs (result xs w).
  Proof.
    iIntros (Hfits) "(_ & Hnew & Hempty & Hbyte & Hrt & Hwrite) Hcache Hloan #Hcredit Hw".
    rewrite /uka_work. destruct xs as [|c [|b xs]].
    - by iApply (uka_zero with "Hnew Hempty Hrt Hwrite Hcache Hloan Hw").
    - iExists c. iSplit; first done.
      iApply (wp_uk_byte with "Hbyte Hrt Hcache Hw"). eapply val_to_of_Z, unit_encoded.
      have H := uj_representable _ _ Hfits. by inversion H.
    - have Hn : 1 < character_count (c :: b :: xs) by rewrite /character_count /=; lia.
      rewrite decide_False; last lia.
      iApply (uka_fresh _ new _ _ _ Hfits with "Hwrite").
      by iApply ("Hcredit" with "[] [] Hw").
  Qed.

  Theorem wp_uka_api api e links new rt :
    uka_entries api e links new rt -∗ text_cache model inner owned rt -∗
    uk_empty_loan inner rt -∗ uk_credit (uka_new e) new CompactASCII -∗
    uk_api model inner owned api CompactASCII.
  Proof.
    iIntros "#Hentries #Hcache #Hloan #Hcredit !>" (d q xs w Hfits Hsize Ha) "Hbytes Hw".
    iPoseProof (uka_prepare _ _ _ _ _ _ _ Hfits with "Hentries Hcache Hloan Hcredit Hw") as "Hwork".
    iPoseProof "Hentries" as "[#Hfn _]".
    iPoseProof (wp__PyUnicode_FromASCII _ _ _ _ _ _ Hfits Ha with "Hfn Hbytes Hwork") as "Hcall".
    iIntros (v Hv). iApply wp_fupd. iApply (wp_wand with "(Hcall [])"); first done.
    iIntros (r) "[$ Hresult]". done.
  Qed.
End Constructors.
