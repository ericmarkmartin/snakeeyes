From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Integral IndexedInteger
  IndexedResult StringBuffers LongConversion RadixRoundTrip.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Reference Conversion IndexedResult StringBuffers
  RadixRoundTrip.
Require SnakeEyes.CAPI.LongConversion.
From SnakeEyes.Examples.Conversion Require Import Code Proof.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable f : formatter W O E.
  Variable buffers : buffer_model W O loc E.
  Variable parser : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable client make fetch parse drop : loc.
  Local Notation action := (RadixRoundTrip.roundtrip m f buffers parser).
  Local Notation release := (LongConversion.release parser).
  Local Notation ints := (LongConversion.integers parser).

  Definition services : iProp Σ :=
    fntbl_entry client (impl_client_base_roundtrip parse make fetch drop) ∗
    spelling_spec m f runtime receiver owned make ∗ utf8_api buffers runtime owned fetch ∗
    retained buffers runtime owned ∗ LongConversion.parse_api parser runtime owned parse ∗
    decref_spec runtime owned release drop ∗ owned_test owned wp_if_precond.

  Theorem wp_roundtrip_client p i b x w :
    radix_value i b ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ post m f buffers parser runtime receiver owned p x b w }}.
  Proof.
    iIntros (Hi) "(Hfn & Hmake & Hfetch & Htrade & Hparse & Hdrop & Htest) Hp Hw".
    iApply (wp_roundtrip_steps client make fetch parse drop p i b _ Hi with "Hfn").
    by iApply (wp_start m f buffers parser runtime receiver owned make fetch parse drop p i b x w Hi
      with "Hmake Hfetch Htrade Hparse Hdrop Htest Hp Hw").
  Qed.

  Theorem wp_roundtrip_exact p i b x w out after :
    radix_value i b -> effect_at (action x b) w out after ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hi Hknown) "Hsvc Hp Hw".
    iPoseProof (wp_roundtrip_client p i b x w Hi with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hr) "H". by apply Hknown in Hr as [-> ->].
  Qed.

  Corollary wp_view_failure p i b x w msg mid e ready after :
    radix_value i b ->
    effect_at (to_base m f x b) w (Returned msg) mid ->
    effect_at (utf8_view buffers msg) mid (Raised e) ready ->
    (∀ last, release msg (Some e) ready last ↔ last = after) ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime after (Some e) }}.
  Proof.
    intros Hi Hmake Hv Hd.
    apply (wp_roundtrip_exact p i b x w (Raised e) after Hi).
    exact (view_failure m f buffers parser x b w msg mid e ready after Hmake Hv Hd).
  Qed.

  Corollary wp_parsed p i b x w msg mid k data cached out built after :
    radix_value i b ->
    effect_at (to_base m f x b) w (Returned msg) mid ->
    effect_at (utf8_view buffers msg) mid (Returned (k,data)) cached ->
    effect_at (read parser data) cached out built ->
    (∀ last, release msg (pending out) built last ↔ last = after) ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ v, receiver p x ∗ new_ref_result runtime owned out after v }}.
  Proof.
    intros Hi Hmake Hv Hr Hd.
    apply (wp_roundtrip_exact p i b x w out after Hi).
    exact (parsed_answer m f buffers parser x b w msg mid k data cached out built after
      Hmake Hv Hr Hd).
  Qed.

  Definition value_post p x b w n v : iProp Σ :=
    receiver p x ∗ ∃ out after, ⌜action x b w out after⌝ ∗
      ⌜match out with
        | Returned value => integer_payload ints after value = Some n
        | Raised _ => True
        end⌝ ∗ new_ref_result runtime owned out after v.

  Theorem wp_value p i b x w tmp n found :
    radix_value i b -> preserves_text m f -> compatible_text f buffers -> preserves_integer parser ->
    effect_at (index m x) w (Returned (tmp,n)) found ->
    canonical_at f found tmp b n -> parser_ready m f buffers parser x b w n ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ value_post p x b w n }}.
  Proof.
    iIntros (Hi Hstable Htext Hkeep Hindex Hcanon Hparser) "Hsvc Hp Hw".
    iPoseProof (wp_roundtrip_client p i b x w Hi with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hr". iExists out,after. iFrame.
    iSplit; first done. iPureIntro. destruct out as [value|e]; last done.
    exact (returned_integer m f buffers parser x b w tmp n found value after
      Hstable Htext Hkeep Hindex Hcanon Hparser Hstep).
  Qed.

  Corollary wp_nondecimal p i b x w tmp n found :
    radix_value i b -> b ≠ 10 ->
    preserves_text m f -> compatible_text f buffers -> preserves_integer parser ->
    effect_at (index m x) w (Returned (tmp,n)) found ->
    services -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ value_post p x b w n }}.
  Proof.
    intros Hi Hb Hstable Htext Hkeep Hindex.
    apply (wp_value p i b x w tmp n found Hi Hstable Htext Hkeep Hindex).
    - by left; left.
    - intros msg mid k data cached Hmake Hv. apply BaseRoundTrip.trusted_parser. by left.
  Qed.
End Client.
