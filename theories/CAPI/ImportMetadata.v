From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ImportMetadata.
From SnakeEyes.Iris Require Import Contract ImportMetadata.
From SnakeEyes.CAPI Require Import Binding Metadata.

Section Metadata.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable m : import_data W O E.
  Variable runtime : W -> option E -> iProp Σ.

  Definition number_entry (api : loc) : binding Σ unit (api_result Z E) :=
    caesium_binding (λ _ : unit, Call (Val api) [])
      (λ v out, val_to_Z v i64 = Some (encode_result id (-1) out).1).

  Definition number_api api := number_spec m (max_int i64) runtime (number_entry api).

  Definition tag_api tag address api := tag_spec tag address static (entry api).

  Lemma wp_known_magic api w n :
    stable_magic m (max_int i64) w n ->
    number_api api -∗ runtime w None -∗
    WP Call (Val api) [] {{ v, ⌜val_to_Z v i64 = Some n⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hstable) "Hapi Hw".
    iPoseProof (run_number m (max_int i64) runtime (number_entry api)
      w n Hstable with "Hapi Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out Hv) "[-> $]". done.
  Qed.
End Metadata.
