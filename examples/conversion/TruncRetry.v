From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RetryOnce TruncGraph TruncCapture TruncRetry.
From SnakeEyes.Iris Require Import ReuseInput.
From SnakeEyes.CAPI Require Import Unary Reference Exception NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code Proof.

Section Retry.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable loan owned : loc -> nat -> iProp Σ.
  Variable client clear api p : loc.
  Local Notation body := (fntbl_entry client (impl_client_long_retry clear api)).
  Local Notation service := (long_spec profile other runtime loan owned api).
  Local Notation handler how := (clear_spec runtime (dismiss how) clear).
  Local Notation test := (owned_test owned wp_if_precond).

  Theorem wp_retry_conversion how m :
    body -∗ service -∗ handler how -∗ test -∗ loan p receiver -∗ runtime (start m) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗
      new_ref_result runtime owned (retry_output how m) (retry_scene how m) v }}.
  Proof.
    iIntros "Hfn Hapi Hclear Htest Hp Hw".
    iPoseProof (wp_long_retry profile other runtime loan owned (dismiss how)
      client clear api p receiver (start m) with "Hfn Hapi Hclear Htest Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "Hr".
    by apply (retry_behavior how m) in Hstep as [-> ->].
  Qed.

  Corollary wp_clear_rebinds :
    body -∗ service -∗ handler Rebind -∗ test -∗
    loan p receiver -∗ runtime (start BadGetter) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗ optional_ref owned (Some seventy_two) v ∗
      runtime (Scene BadGetter true false
        [Bind original; Release getter_error None; Bind replacement; Warning; Invoke newer]) None }}.
  Proof. exact (wp_retry_conversion Rebind BadGetter). Qed.

  Corollary wp_second_exception :
    body -∗ service -∗ handler Keep -∗ test -∗
    loan p receiver -∗ runtime (start BadGetter) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (Scene BadGetter false false [Bind original; Release getter_error None; Bind original])
        (Some getter_error) }}.
  Proof. exact (wp_retry_conversion Keep BadGetter). Qed.

  Corollary wp_recover_index_error :
    body -∗ service -∗ handler Keep -∗ test -∗
    loan p receiver -∗ runtime (start BadIndex) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗ optional_ref owned (Some seventy_two) v ∗
      runtime (Scene BadIndex true true
        [Bind original; Warning; Invoke captured; Unbind None; Index;
         Release provisional (Some index_error); Release index_error None;
         Bind replacement; Warning; Invoke newer]) None }}.
  Proof. exact (wp_retry_conversion Keep BadIndex). Qed.
End Retry.
