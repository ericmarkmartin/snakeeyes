From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult
  Floating ComplexMethods ComplexAccess ComplexTrace ComplexGraph ComplexCases.
From SnakeEyes.CAPI Require Import Unary Floating ComplexMethods.
From SnakeEyes.Examples.Floating Require Import Code Proof ComplexMethods.

Section Clients.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable borrow : loc -> nat -> iProp Σ.
  Variable decode : val -> option symbol.
  Local Notation spec := (access_spec profile runtime borrow decode).
  Local Notation handle q := (borrow q receiver).

  Theorem wp_first k imag client api q :
    fntbl_entry client (extractor (part imag) api) -∗ spec imag api -∗
    handle q -∗ runtime (start k) None -∗
    WP call_ptr client q {{ v, handle q ∗
      ⌜represents decode v (encode_result id MinusOne (reply imag k)).1⌝ ∗
      runtime (final k) (pending (reply imag k)) }}.
  Proof.
    exact (wp_access profile runtime borrow decode imag client api q receiver
      (start k) _ _ (component_call k imag)).
  Qed.

  Theorem wp_rebound k first real imag get_real get_imag q :
    outcome k = Returned first ->
    fntbl_entry real (impl_client_real get_real) -∗ spec false get_real -∗
    fntbl_entry imag (impl_client_imag get_imag) -∗ spec true get_imag -∗
    handle q -∗ runtime (start k) None -∗
    WP call_ptr real q {{ r, WP call_ptr imag q {{ i, handle q ∗
      ⌜represents decode r first.1⌝ ∗ ⌜represents decode i Seven⌝ ∗
      runtime (second_scene (final k)) None }} }}.
  Proof.
    intros H. have Hfirst := first_call k. rewrite H in Hfirst.
    exact (wp_separate_reads profile runtime borrow decode real imag get_real get_imag
      q receiver (start k) first (final k) (Returned final_pair) _
      Hfirst (second_call (final k) (successful_edit k first H))).
  Qed.

  (* Neither call sees a pair (-1,7). The first reads (-1,2), then
     the second selects the replacement and reads (4,7). *)
  Corollary wp_mixed real imag get_real get_imag q :
    fntbl_entry real (impl_client_real get_real) -∗ spec false get_real -∗
    fntbl_entry imag (impl_client_imag get_imag) -∗ spec true get_imag -∗
    handle q -∗ runtime (start OrdinaryCall) None -∗
    WP call_ptr real q {{ r, WP call_ptr imag q {{ i, handle q ∗
      ⌜represents decode r MinusOne⌝ ∗ ⌜represents decode i Seven⌝ ∗
      runtime (second_scene (final OrdinaryCall)) None }} }}.
  Proof. exact (wp_rebound OrdinaryCall provisional real imag get_real get_imag q eq_refl). Qed.

  Corollary wp_fallback client api q :
    fntbl_entry client (impl_client_imag api) -∗ spec true api -∗
    handle q -∗ runtime (start Real) None -∗
    WP call_ptr client q {{ i, handle q ∗ ⌜represents decode i Zero⌝ ∗
      runtime (final Real) None }}.
  Proof. exact (wp_first Real true client api q). Qed.

  Theorem wp_direct imag client api q w :
    fntbl_entry client (extractor (part imag) api) -∗ spec imag api -∗
    borrow q subclass -∗ runtime w None -∗
    WP call_ptr client q {{ v, borrow q subclass ∗
      ⌜represents decode v (component imag provisional)⌝ ∗ runtime w None }}.
  Proof.
    exact (wp_native profile runtime borrow decode imag client api q subclass w provisional eq_refl).
  Qed.
End Clients.
