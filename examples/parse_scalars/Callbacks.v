From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IntegerWidths Integral IndexedInteger
  Codecs ParseArgs ParseScalars ScalarOrder.
From SnakeEyes.CAPI Require Import Reference AsciiConversion ParseUnits ParseScalars.
From SnakeEyes.Examples.ParseScalars Require Import Code Proof.

Section Callbacks.
  Context `{!refinedcG Σ}.
  Variable codecs : codec_model world obj integer_error.
  Variable runtime : world -> option integer_error -> iProp Σ.
  Variable receiver : loc -> obj -> iProp Σ.
  Local Notation input := (λ h, live_argument receiver h (Some Args)).
  Local Notation parse n := (scalar_api (model codecs n) runtime receiver [IntOut;SizeOut]).

  (* Both outcomes use the value installed during truth testing. *)
  Theorem wp_set_next n client api h f p q prev old :
    fntbl_entry client (impl_client_pair api) -∗ parse n api -∗
    input h -∗ name f [112;110] -∗ saved i32 p prev -∗ saved ssize_t q old -∗
    runtime start None -∗
    WP unit_call scalar_args client (h,f,[(Predicate,p,prev);(SignedSize,q,old)]) {{ v,
      input h ∗ name f [112;110] ∗ stored i32 p 1 ∗
        ((⌜in_field true 64 n ∧ val_to_Z v i32 = Some 1⌝ ∗
          stored ssize_t q n ∗ runtime (finished n) None) ∨
         (⌜¬in_field true 64 n ∧ val_to_Z v i32 = Some 0⌝ ∗
          saved ssize_t q old ∗ runtime (early_error n) (Some OutsideRange))) }}.
  Proof.
    iIntros "Hfn Hparse Ht Hf Hp Hq Hw".
    iPoseProof (wp_after_truth (model codecs n) runtime receiver client api h f Args
      ScalarOrder.Setter ScalarOrder.Reader [112;110] start true (changed n) p q prev old eq_refl
      (or_introl eq_refl) ltac:(by intros r after [_ H])
      with "Hfn Hparse Ht Hf Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (r after [Hread Hv]) "[Hd Hw]".
    apply (size_result n) in Hread as [(Hfit & -> & ->)|(Hbad & -> & ->)].
    - iLeft. by iFrame.
    - iRight. by iFrame.
  Qed.
End Callbacks.
