From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IndexedInteger
  BaseLiteral Conversion IndexedResult IndexedProjection.
Require SnakeEyes.Iris.IndexedResult.
From SnakeEyes.CAPI Require Import Unary Indexed Reference ObjectCall Conversion IndexedResult.
From SnakeEyes.Examples.Conversion Require Import Code.

Section Calls.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation post := (conversion_post runtime receiver owned).

  Local Notation indexed := (index_spec m runtime receiver owned).
  Local Notation base_call := (spelling_spec m f runtime receiver owned).

  Theorem wp_index_client client api p x w :
    fntbl_entry client (impl_client_index api) -∗ indexed api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ post p x (public_index m x w) }}.
  Proof.
    rewrite index_equiv. iIntros "Hfn #Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply ("Hapi" with "Hp Hw").
  Qed.

  Theorem wp_spelling_client client api p i b x w :
    radix_value i b ->
    fntbl_entry client (impl_client_to_base api) -∗ base_call api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ post p x (to_base m f x b w) }}.
  Proof.
    rewrite spelling_equiv. iIntros (Hi) "Hfn #Hapi Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ b with "Hfn"); first done.
    by iApply ("Hapi" $! p i b x w with "[//] Hp Hw").
  Qed.

  Corollary wp_existing_reference client api p x tmp n w mid :
    effect_at (index m x) w (Returned (tmp,n)) mid -> exact_integer (base m) mid tmp ->
    fntbl_entry client (impl_client_index api) -∗ indexed api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ optional_ref owned (Some tmp) v ∗ runtime mid None }}.
  Proof.
    iIntros (Hi He) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_index_known m runtime receiver owned api p x w (Returned tmp) mid
      (exact_answer m x tmp n w mid Hi He) with "Hapi Hp Hw").
  Qed.

  Corollary wp_subclass client api p x tmp n w mid out ready after :
    effect_at (index m x) w (Returned (tmp,n)) mid -> ¬exact_integer (base m) mid tmp ->
    effect_at (construct (base m) MakeInt n) mid out ready ->
    (∀ last, release m tmp (pending out) ready last ↔ last = after) ->
    fntbl_entry client (impl_client_index api) -∗ indexed api -∗
    receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hi Hsub Hcopy Hd) "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_index_known m runtime receiver owned api p x w out after
      (subclass_answer m x tmp n w mid out ready after Hi Hsub Hcopy Hd) with "Hapi Hp Hw").
  Qed.

  Corollary wp_formatted client api p i b x tmp n w mid out ready after :
    radix_value i b -> valid_base b -> effect_at (index m x) w (Returned (tmp,n)) mid ->
    effect_at (format f tmp b n) mid out ready ->
    (∀ last, release m tmp (pending out) ready last ↔ last = after) ->
    fntbl_entry client (impl_client_to_base api) -∗ base_call api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hv Hb Hi Hrender Hd) "Hfn Hapi Hp Hw".
    iApply (wp_forward_int i32 _ _ _ _ b with "Hfn"); first done.
    by iApply (wp_spelling_known m f runtime receiver owned api p i b x w out after Hv
      (formatted_answer m f x b tmp n w mid out ready after Hb Hi Hrender Hd) with "Hapi Hp Hw").
  Qed.

  Theorem wp_canonical client api p i b x tmp n w mid :
    radix_value i b -> preserves_text m f ->
    effect_at (index m x) w (Returned (tmp,n)) mid -> canonical_at f mid tmp b n ->
    fntbl_entry client (impl_client_to_base api) -∗ base_call api -∗
    receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗
      ∃ out after, ⌜to_base m f x b w out after⌝ ∗
        ⌜match out with
          | Returned value => string_payload f after value = Some (literal b n)
          | Raised _ => True
          end⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hv Hstable Hi Hcanonical) "Hfn Hapi Hp Hw".
    iPoseProof (wp_spelling_client client api p i b x w Hv with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H").
    iIntros (v) "[$ H]". iDestruct "H" as (out after Hstep) "Hr".
    iExists out,after. iFrame. iSplit; first done. iPureIntro.
    destruct out as [value|e]; last done.
    exact (canonical_value m f x b tmp n w mid value after Hstable Hi Hcanonical Hstep).
  Qed.
End Calls.
