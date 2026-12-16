From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Integral IndexedInteger
  Methods MethodIndex IndexedResult StringBuffers LongConversion RadixRoundTrip.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Indexed Reference Conversion IndexedResult StringBuffers
  RadixRoundTrip RetainedCache.
Require SnakeEyes.CAPI.LongConversion.
From SnakeEyes.Examples.Conversion Require Import Code RoundTrip.

Section Client.
  Context `{!refinedcG Σ} {W O E Slot : Type} `{Countable O}.
  Variable methods : method_model W O Slot E.
  Variable protocol : index_protocol W O E.
  Variable f : formatter W O E.
  Variable buffers : buffer_model W O loc E.
  Variable parser : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver root : loc -> O -> iProp Σ.
  Variable contents : O -> option (loc * text).
  Local Notation m := (through_methods methods protocol).
  Local Notation owned := (anchored root contents).

  (* A stored integer bypasses __index__, including on a subclass.
     A stable cache reservation supplies the entire UTF-8 trade.
     Neither Python decimal worker participates in this path. *)
  Theorem wp_known_integer client make fetch parse drop p i b x w n :
    radix_value i b -> b ≠ 10 ->
    integer_payload (numbers protocol) w x = Some n -> stable buffers contents ->
    preserves_text m f -> compatible_text f buffers -> preserves_integer parser ->
    fntbl_entry client (impl_client_base_roundtrip parse make fetch drop) -∗
    spelling_spec m f runtime receiver owned make -∗ utf8_api buffers runtime owned fetch -∗
    LongConversion.parse_api parser runtime owned parse -∗
    decref_spec runtime owned (LongConversion.release parser) drop -∗
    owned_test root wp_if_precond -∗ receiver p x -∗ runtime w None -∗
    WP call_index client p i {{ value_post m f buffers parser runtime receiver owned p x b w n }}.
  Proof.
    iIntros (Hi Hb Hn Hstable Htext Hcompat Hpreserve) "Hfn Hmake Hview Hparse Hdrop Htest Hp Hw".
    have Hindex : effect_at (index m x) w (Returned (x,n)) w by
      intros out after; apply (integer_index methods protocol x w n out after Hn).
    iApply (wp_nondecimal m f buffers parser runtime receiver owned client make fetch parse drop
      p i b x w x n w Hi Hb Htext Hcompat Hpreserve Hindex with "[-Hp Hw] Hp Hw").
    rewrite /services. iFrame.
    iSplitR; first by iApply (anchored_trade buffers runtime root contents Hstable).
    by iApply (anchored_test with "Htest").
  Qed.
End Client.
