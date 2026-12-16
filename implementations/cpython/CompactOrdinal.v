From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeInline UnicodeData UnicodeHeader
  CharData CharWrite UnicodeChar UnicodeAllocation CreatedText OrdinalApi.

Local Open Scope Z_scope.

Section Cell.
  Context `{!refinedcG Σ}.

  Definition character_storage p n (R : iProp Σ) :=
    (compact_header p (character_width n) false ∗
      inline_data p false ↦|it_layout (character_type n)| ∗
      (∀ v, ⌜val_to_Z v (character_type n) = Some n⌝ -∗
        compact_header p (character_width n) false -∗ inline_data p false ↦ v -∗ R))%I.

  Lemma storage_character_space api e p n R :
    data_entries api e (CompactData false) -∗ character_storage p n R -∗
    character_space api p n R.
  Proof.
    iIntros "Hentries (Hheader & Hcell & Hpublish)".
    iDestruct (compact_kind_loan with "Hheader") as "[$ Hclose]".
    iIntros "Hkind".
    iAssert (loc_in_bounds (inline_data p false) 0) as "#Hbound".
    { iDestruct "Hcell" as (old) "(_ & _ & Hold)".
      by iApply (heap_mapsto_loc_in_bounds_0 with "Hold"). }
    iPoseProof (wp_unicode_inline with "Hentries (Hclose Hkind) Hbound") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (d) "[%Heq Hheader]". subst d.
    iExists (inline_data p false). iFrame "Hcell".
    iSplit; first by iPureIntro; apply val_to_of_loc.
    iIntros (v Hv) "Hcell". by iApply ("Hpublish" with "[] Hheader Hcell").
  Qed.
End Cell.

Section Allocation.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition wide_storage e :=
    (□ ∀ v n w, ⌜val_to_Z v u32 = Some n ∧ 256 ≤ n ≤ 1114111⌝ -∗ runtime w None -∗
      WP allocate_character e v {{ unicode_space (unavailable_text model runtime [n] w)
        (λ p, character_storage p n (created_text model runtime owned [n] w p)) }})%I.

  Theorem wide_character_data e links :
    data_entries (ch_data e) links (CompactData false) -∗
    wide_storage e -∗ wide_character model runtime owned e.
  Proof.
    iIntros "#Hentries #Hwide !>" (v n w Hv) "Hw".
    iApply (wp_wand with "(Hwide [//] Hw)"). iIntros (r) "[Hfail|Hok]"; first by iLeft.
    iRight. iDestruct "Hok" as (u Hu) "[Htest Hstorage]".
    iExists u. iFrame "Htest". iSplit; first done.
    by iApply (storage_character_space with "Hentries Hstorage").
  Qed.
End Allocation.
