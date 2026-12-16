From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text.
From SnakeEyes.CAPI Require Import Reference ObjectCall Text.
From SnakeEyes.CPython Require Import UnicodeCharCode UnicodeAllocation CharAddress
  CharData CharWrite UnicodeChar UnicodeOrdinal CachedText CreatedText.

Local Open Scope Z_scope.

Section Ordinal.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation post := (object_post runtime owned).
  Local Notation created := (created_text model runtime owned).
  Local Notation failed := (unavailable_text model runtime).

  Definition wide_character e :=
    (□ ∀ v n w, ⌜val_to_Z v u32 = Some n ∧ 256 ≤ n ≤ 1114111⌝ -∗ runtime w None -∗
      WP allocate_character e v {{ unicode_space (failed [n] w)
        (λ u, character_space (ch_data e) u n (created [n] w u)) }})%I.

  Definition value_error e :=
    (□ ∀ w, runtime w None -∗ WP ordinal_failure e
      {{ _, ∃ err after, ⌜fail_text model BadOrdinal w err after⌝ ∗ runtime after (Some err) }})%I.

  (* PyUnicode_New initializes the kind and lends its data cell.
     The object enters the text model only after the generated write. *)
  Lemma wp_character_built e api rt v n w :
    val_to_Z v u32 = Some n -> codepoint n ->
    fntbl_entry api (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗ text_cache model runtime owned rt -∗
    wide_character e -∗ runtime w None -∗
    WP Call (Val api) [Val v] {{ post (build model [n] w) }}.
  Proof.
    iIntros (Hv Hn) "Hfn Hget Hkind Hrt Hcache #Hwide Hw". unfold codepoint in Hn.
    destruct (decide (n < 256)) as [Hsmall|Hlarge].
    - iPoseProof (wp_unicode_char_cached _ _ _ _ _ Hv Hsmall with "Hfn Hget Hrt") as "Hrun".
      have Hit : cached_text rt [n] (char_cache rt n) by constructor; lia.
      iPoseProof (wp_cached_text _ _ _ _ _ _ _ _ Hit with "Hcache Hw Hrun") as "Hout".
      iApply (wp_wand with "Hout"). iIntros (r) "H".
      iDestruct "H" as (x [_ Hbuild]) "H". iExists (Returned x), w. by iFrame.
    - iApply (wp_unicode_char _ _ _ _ _ Hv with "Hfn").
      rewrite /character_route decide_False; last done.
      iPoseProof ("Hwide" $! v n w with "[] Hw") as "Halloc".
      { iPureIntro. split; [done|lia]. }
      iApply (wp_wand with "Halloc"). iIntros (u) "[[Hv Hbad]|Hok]".
      + iLeft. iFrame "Hv". by iApply (unavailable_text_post with "Hbad").
      + iRight. iDestruct "Hok" as (p Hp) "[Htest Hcell]".
        iExists p. iFrame "Htest Hkind". iSplit; first done.
        iApply (character_space_mono with "Hcell"). iApply created_text_post.
  Qed.

  Theorem wp_ordinal_api o e api rt :
    fntbl_entry api (ordinal_body o) -∗ fntbl_entry (ord_char o) (character_body e) -∗
    fntbl_entry (ch_cached e) (impl_get_latin1_char rt) -∗
    fntbl_entry (ch_kind e) impl_snakeeyes_unicode_kind -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗
    text_cache model runtime owned rt -∗ wide_character e -∗ value_error o -∗
    ordinal_spec model runtime owned api.
  Proof.
    iIntros "#Hfn #Hchar #Hget #Hkind #Hrt #Hcache #Hwide #Herr !>" (v n w Hv) "Hw".
    rewrite -object_effect_equiv.
    iApply (wp_PyUnicode_FromOrdinal _ _ _ _ _ Hv with "Hfn").
    rewrite /ordinal_route /ordinal. destruct (decide (0 ≤ n ≤ 1114111)) as [Hok|Hbad].
    - have Hvalid : ((0 <=? n) && (n <=? 1114111))%bool = true.
      { apply andb_true_iff. split; apply Z.leb_le; lia. }
      rewrite Hvalid. iIntros (x Hx).
      by iApply (wp_character_built _ _ _ _ _ _ Hx Hok with
        "Hchar Hget Hkind Hrt Hcache Hwide Hw").
    - have Hinvalid : ((0 <=? n) && (n <=? 1114111))%bool = false.
      { apply andb_false_iff. destruct (decide (n < 0)); [left|right]; apply Z.leb_gt; lia. }
      rewrite Hinvalid. iApply (wp_wand with "(Herr Hw)"). iIntros (r) "H".
      iDestruct "H" as (err after Hstep) "Hw". iExists (Raised err), after.
      iSplit; first by iPureIntro; exists err. iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.
End Ordinal.
