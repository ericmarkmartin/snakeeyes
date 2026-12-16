From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Integral IndexedResult
  StringBuffers LongConversion RadixRoundTrip IndexedPool IndexedObservation IndexedAlias.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Conversion IndexedResult.
From SnakeEyes.Examples.Conversion Require Import Code RoundTrip.

Section Result.
  Context `{!refinedcG Σ}.
  Variable runtime : history -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.

  Theorem wp_observed_index cfg client api p :
    fntbl_entry client (impl_client_index api) -∗
    index_spec (profile cfg) runtime receiver owned api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_ptr client p {{ v, receiver p source ∗
      new_ref_result runtime owned (index_output cfg) (index_trace cfg) v }}.
  Proof.
    iIntros "Hfn Hapi Hp Hw". iApply (wp_forward_ptr with "Hfn").
    by iApply (wp_index_known _ runtime receiver owned api p source [] _ _
      (index_exact cfg) with "Hapi Hp Hw").
  Qed.

  Theorem wp_observed_base cfg client api p i b :
    radix_value i b ->
    fntbl_entry client (impl_client_to_base api) -∗
    spelling_spec (profile cfg) (service cfg) runtime receiver owned api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_index client p i {{ v, receiver p source ∗
      new_ref_result runtime owned (base_output cfg b) (base_trace cfg b) v }}.
  Proof.
    iIntros (Hi) "Hfn Hapi Hp Hw". iApply (wp_forward_int i32 _ _ _ _ b with "Hfn"); first done.
    by iApply (wp_spelling_known _ _ runtime receiver owned api p i b source [] _ _
      Hi (base_exact cfg b) with "Hapi Hp Hw").
  Qed.

  Corollary wp_copy_failure n client api p :
    fntbl_entry client (impl_client_index api) -∗
    index_spec (profile (Plan n false true Standard)) runtime receiver owned api -∗
    receiver p source -∗ runtime [] None -∗
    WP call_ptr client p {{ v, receiver p source ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime [Invoke; Warn; Copy; Drop temporary (Some copy_id)] (Some copy_id) }}.
  Proof. exact (wp_observed_index (Plan n false true Standard) client api p). Qed.

  (* Physical pointer equality additionally uses a stable address
     interpretation for both sorts of object handle. *)
  Variable address : nat -> loc.
  Definition fixed (token : loc -> nat -> iProp Σ) p x : iProp Σ :=
    ⌜p = address x⌝ ∗ token p x.

  Theorem wp_aliased_address n client api p i :
    cutoff <= Z.abs n -> radix_value i 10 ->
    fntbl_entry client (impl_client_to_base api) -∗
    spelling_spec (profile (alias_plan n)) (service (alias_plan n)) runtime
      (fixed receiver) (fixed owned) api -∗
    fixed receiver p source -∗ runtime [] None -∗
    WP call_index client p i {{ v, ⌜val_to_loc v = Some p⌝ ∗
      fixed receiver p source ∗ fixed owned p source ∗
      runtime [Invoke; Warn; Render temporary 10; Drop temporary None] None }}.
  Proof.
    iIntros (Hlarge Hi) "Hfn Hapi Hp Hw".
    destruct (alias_trace n Hlarge) as (_ & _ & Hanswer & _).
    iApply (wp_forward_int i32 _ _ _ _ 10 with "Hfn"); first done.
    iPoseProof (wp_spelling_known _ _ runtime (fixed receiver) (fixed owned) api p i 10 source [] _ _
      Hi Hanswer with "Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[[%Hp Hx] [Hout $]]".
    iDestruct "Hout" as (q [Hv Hnz]) "[%Hq Ho]".
    have He : q = p by congruence. clear Hq. subst q. rewrite /fixed. by iFrame.
  Qed.

  Variable buffers : buffer_model history nat loc nat.
  Variable parser : long_model history nat nat.

  Theorem wp_aliased_roundtrip n client make fetch parse drop p i :
    cutoff <= Z.abs n -> radix_value i 10 ->
    compatible_text (service (alias_plan n)) buffers -> preserves_integer parser ->
    services (profile (alias_plan n)) (service (alias_plan n)) buffers parser
      runtime receiver owned client make fetch parse drop -∗
    receiver p source -∗ runtime [] None -∗
    WP call_index client p i {{ v, receiver p source ∗ ∃ out after,
      ⌜RadixRoundTrip.roundtrip (profile (alias_plan n)) (service (alias_plan n))
        buffers parser source 10 [] out after⌝ ∗
      ⌜match out with
        | Returned obj => integer_payload (integers parser) after obj = Some 255 ∧ n ≠ 255
        | Raised _ => True
        end⌝ ∗ new_ref_result runtime owned out after v }}.
  Proof.
    iIntros (Hlarge Hi Htext Hkeep) "Hsvc Hp Hw".
    iPoseProof (wp_roundtrip_client _ _ buffers parser runtime receiver owned
      client make fetch parse drop p i 10 source [] Hi with "Hsvc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hr". iExists out,after. iFrame.
    iSplit; first done. iPureIntro. destruct out as [value|e]; last done.
    exact (alias_integer buffers parser n value after Hlarge Htext Hkeep Hstep).
  Qed.
End Result.
