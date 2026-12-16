From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace RetryOnce
  Floating ComplexMethods ComplexAccess ComplexGraph ComplexCases ComplexRetry.
From SnakeEyes.CAPI Require Import Unary Floating Exception OptionalObject
  ComplexMethods ScalarRetry.
From SnakeEyes.Examples.Floating Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable borrow : loc -> nat -> iProp Σ.
  Variable decode : val -> option symbol.
  Variable exception_type : scene -> nat -> loc.
  Variable client api clear occurred : loc.
  Local Notation fn := (impl_client_imag_retry_error api clear occurred).
  Local Notation spec := (access_spec profile runtime borrow decode true api).
  Local Notation handle q := (borrow q receiver).
  Local Notation probe := (occurred_spec runtime exception_type occurred).
  Local Notation test := (test_indicator runtime exception_type).
  Local Notation reset := (clear_spec runtime dismiss clear).

  Theorem wp_retry_case k q :
    fntbl_entry client fn -∗ spec -∗ probe -∗ test -∗ reset -∗
    handle q -∗ runtime (start k) None -∗
    WP call_ptr client q {{ v, handle q ∗
      ⌜indicator_value exception_type (retry_scene k) (pending (retry_reply true k)) v⌝ ∗
      runtime (retry_scene k) (pending (retry_reply true k)) }}.
  Proof.
    rewrite access_spec_equiv.
    iIntros "Hfn Hapi Hprobe Htest Hclear Hx Hw".
    iPoseProof (wp_imag_retry (installed profile) runtime borrow decode exception_type
      client api clear occurred dismiss q receiver (start k)
      with "Hfn Hapi Hprobe Htest Hclear Hx Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hrun) "H".
    apply (installed_at true k) in Hrun as [-> ->]. done.
  Qed.

  Corollary wp_replaced_on_clear q :
    fntbl_entry client fn -∗ spec -∗ probe -∗ test -∗ reset -∗
    handle q -∗ runtime (start BodyError) None -∗
    WP call_ptr client q {{ v, handle q ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (retry_scene BodyError) None }}.
  Proof. exact (wp_retry_case BodyError q). Qed.

  Corollary wp_final_error q :
    fntbl_entry client fn -∗ spec -∗ probe -∗ test -∗ reset -∗
    handle q -∗ runtime (start GetterError) None -∗
    WP call_ptr client q {{ v, handle q ∗
      ⌜val_to_loc v = Some (exception_type (retry_scene GetterError) lookup_error) /\
        (exception_type (retry_scene GetterError) lookup_error).2 ≠ 0⌝ ∗
      runtime (retry_scene GetterError) (Some lookup_error) }}.
  Proof. exact (wp_retry_case GetterError q). Qed.
End Clients.
