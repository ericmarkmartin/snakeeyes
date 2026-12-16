From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CPython Require Import CharAddress CharCache CachedText CreatedText
  UnicodeEmpty UnicodeClass UnicodeNewFrame UnicodeCloneEmpty UnicodeFromASCII
  UnicodeSpanStorage UnicodeSpanReserve.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.UnicodeFromCode.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation result := (uk_result model inner owned).

  Lemma uk_cached rt xs p w :
    cached_text rt xs p ->
    text_cache model inner owned rt -∗ inner w None -∗ result xs w (val_of_loc p).
  Proof.
    iIntros (Hcached) "#Hcache Hw".
    iMod ("Hcache" $! xs p w with "[] Hw") as (x Hbuild) "[Hx Hw]"; first done.
    iModIntro. iApply created_text_post. iExists x, w. by iFrame.
  Qed.

  Lemma wp_uk_byte api rt v c w :
    val_to_Z v u8 = Some c ->
    fntbl_entry api (UnicodeCharCode.impl_get_latin1_char rt) -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    text_cache model inner owned rt -∗ inner w None -∗
    WP Call (Val api) [Val v] {{ result [c] w }}.
  Proof.
    iIntros (Hv) "Hfn Hrt Hcache Hw".
    iPoseProof (wp_get_latin1_char _ _ _ _ Hv with "Hfn Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iApply (uk_cached with "Hcache Hw"). apply CacheByte.
    have H := val_to_Z_in_range _ _ _ Hv. change (0 ≤ c ≤ 255) in H. lia.
  Qed.

  Definition uk_empty_loan rt :=
    (□ ∀ w, inner w None -∗ ∃ bits,
       clone_blank (empty_unicode rt) bits ∗
       (clone_blank (empty_unicode rt) bits -∗ inner w None))%I.

  Lemma uka_zero e new rt links w :
    fntbl_entry (uka_new e) (new_body new) -∗
    fntbl_entry (nu_empty new) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    uk_writes (uka_copy e) (uka_data e) links CompactASCII -∗
    text_cache model inner owned rt -∗ uk_empty_loan rt -∗ inner w None -∗
    uka_request e [] (result [] w).
  Proof.
    iIntros "Hnew Hempty Hrt Hwrite Hcache #Hloan Hw".
    iDestruct ("Hloan" with "Hw") as (bits) "[Hblank Hclose]".
    iAssert (loc_in_bounds (empty_unicode rt) (UnicodeRecord.new_extent CompactASCII)) as "#Hz".
    { by iDestruct "Hblank" as "(_ & $ & _)". }
    iPoseProof (clone_blank_result _ _ _ CompactASCII with "Hnew Hempty Hrt Hz") as "Hmake".
    iExists False%I, (λ p, ⌜p = empty_unicode rt⌝)%I. iFrame "Hmake".
    iSplit; first by iIntros "[]".
    iIntros (p ->). iApply (uk_copy_empty with "Hwrite Hblank").
    iIntros "Hblank". iApply (uk_cached with "Hcache (Hclose Hblank)"). constructor.
  Qed.
End Cache.
