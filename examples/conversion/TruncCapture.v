From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace IntegralMethods
  NumberLong TruncGraph TruncCapture.
From SnakeEyes.CAPI Require Import Unary Reference NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code NumberLong.

Section Capture.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable loan owned : loc -> nat -> iProp Σ.
  Local Notation contract := (long_spec profile other runtime loan owned).

  Theorem wp_first_conversion m client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p receiver -∗ runtime (start m) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗
      new_ref_result runtime owned (first_result m) (first_scene m) v }}.
  Proof.
    exact (wp_long_known_client profile other runtime loan owned client api p
      receiver (start m) _ _ (first_call m)).
  Qed.

  Corollary wp_failed_index client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p receiver -∗ runtime (start BadIndex) None -∗
    WP call_ptr client p {{ v, loan p receiver ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (Scene BadIndex true true
        [Bind original; Warning; Invoke captured; Unbind None; Index;
         Release provisional (Some index_error)]) (Some index_error) }}.
  Proof. exact (wp_first_conversion BadIndex client api p). Qed.

  (* The first owned answer survives the second method lookup, warning
     and call. The receiver resides in a different class graph by then. *)
  Theorem wp_convert_twice client api p :
    fntbl_entry client (impl_client_long api) -∗ contract api -∗
    loan p receiver -∗ runtime (start Normal) None -∗
    WP call_ptr client p {{ first, WP call_ptr client p {{ second,
      loan p receiver ∗ optional_ref owned (Some ninety_one) first ∗
      optional_ref owned (Some seventy_two) second ∗ runtime second_scene None }} }}.
  Proof.
    iIntros "#Hfn #Hapi Hp Hw".
    iPoseProof (wp_first_conversion Normal client api p with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (first) "(Hp & H1 & Hw)".
    iPoseProof (wp_long_known_client profile other runtime loan owned client api p
      receiver _ _ _ second_call with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (second) "(Hp & H2 & Hw)". by iFrame.
  Qed.
End Capture.
