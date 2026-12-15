From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result CodecErrors.
From SnakeEyes.Iris Require Import Contract ObjectCall CodecErrors.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall.

Section Handlers.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : handler_model W O E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition codec_spec op (api : loc) :=
    handler_spec model (max_int i32) runtime receiver op (object_binding owned_ref (call_ptr api)).

  Lemma wp_handler op api p x w :
    admissible model op (max_int i32) x w ->
    codec_spec op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗
      object_post runtime owned_ref (handle model op x w) v }}.
  Proof.
    iIntros (Hok) "#Hapi Hp Hw".
    iPoseProof ("Hapi" with "[] Hp Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href Hpost]". iDestruct "Hpost" as (after Hout) "[$ Hw]".
    rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -result_reference_equiv. iFrame.
  Qed.

  Lemma wp_strict api p x w :
    codec_spec Strict api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p x ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      ∃ e after, runtime after (Some e) }}.
  Proof.
    iIntros "Hapi Hp Hw".
    iPoseProof (run_strict with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)".
    iDestruct "H" as (e after ->) "Hw". iFrame "Href". iExists e, after. done.
  Qed.
End Handlers.
