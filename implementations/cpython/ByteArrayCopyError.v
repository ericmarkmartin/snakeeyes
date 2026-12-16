From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ByteArrayBoundary.
From SnakeEyes.Examples.StringBuffers Require Import Code Copy ArrayFrame ArrayFirst ArrayZero.
Require SnakeEyes.Examples.Codecs.Code.

Local Open Scope Z_scope.

Section Error.
  Context `{!refinedcG Σ}.
  Implicit Types (Err : iProp Σ).

  (* These three clients propagate either boundary error without a
     view, release or addressability assumption about the source. *)
  Lemma wp_sized_array_error client api src v n Err :
    val_to_Z v i64 = Some n ->
    fntbl_entry client (Codecs.Code.impl_client_sized_array api) -∗
    array_failure api src v Err -∗ array_failure client src v Err.
  Proof.
    iIntros (Hv) "Hfn Hfail". by iApply (wp_forward_index _ _ _ _ n with "Hfn Hfail").
  Qed.

  Lemma wp_array_first_error client api drop first src v n Err :
    val_to_Z v i64 = Some n -> fntbl_entry client (impl_client_array_first api drop first) -∗
    array_failure api src v Err -∗
    WP call_index client src v {{ r, ⌜val_to_Z r i32 = Some (-1)⌝ ∗ Err }}.
  Proof.
    iIntros (Hv) "Hfn Hfail".
    iPoseProof (wp_array_first _ _ _ _ _ _ _ [] Err False%I Hv with "Hfn [Hfail]") as "Hcall".
    { iApply (wp_wand with "Hfail"). iIntros (u) "Herr". by iLeft. }
    iApply (wp_wand with "Hcall"). iIntros (r) "[$|[_ []]]".
  Qed.

  Lemma wp_array_zero_error client api zero src v n Err :
    val_to_Z v i64 = Some n -> fntbl_entry client (impl_client_array_zero api zero) -∗
    array_failure api src v Err -∗ array_failure client src v Err.
  Proof.
    iIntros (Hv) "Hfn Hfail".
    iPoseProof (wp_array_zero _ _ _ _ _ _ Err (λ _, False%I) Hv with "Hfn [Hfail]") as "Hcall".
    { iApply (wp_wand with "Hfail"). iIntros (u) "Herr". by iLeft. }
    iApply (wp_wand with "Hcall"). iIntros (r) "[$|(%p & _ & [])]".
  Qed.
End Error.
