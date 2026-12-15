From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Modules ImportCache RelativeNames ImportLevel.
From SnakeEyes.Iris Require Import Contract ImportLevel.
From SnakeEyes.CAPI Require Import Reference ObjectCall AsciiConversion.

Definition import_call {S} (ptr : S -> loc) (api : loc) (args : S * loc * loc * loc * val) :=
  let '(p,g,l,f,v) := args in
  Call (Val api) [Val (ptr p); Val g; Val l; Val f; Val v].

Section Level.
  Context `{!refinedcG Σ}.
  Context {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation number := (λ v n, val_to_Z v i32 = Some n).
  Let ops := module_ops (registry (resolution m)).

  Definition object_api api :=
    object_spec m runtime (live_argument receiver) number
      (object_binding owned (import_call id api)).

  Definition bytes_api api :=
    bytes_spec m runtime (live_argument receiver) number name
      (object_binding owned (import_call fst api)).

  Lemma wp_top_level api p key s w :
    payload (strings (codec_ops ops)) w key = Some s -> s <> [] -> first_part s = None ->
    object_api api -∗ live_argument receiver p (Some key) -∗ runtime w None -∗
    WP import_call id api (p,NULL_loc,NULL_loc,NULL_loc,i2v 0 i32)
      {{ v, live_argument receiver p (Some key) ∗ object_post runtime owned (direct_result m key w) v }}.
  Proof.
    iIntros (Htext Hne Hplain) "Hapi Hp Hw".
    iPoseProof (run_top m runtime (live_argument receiver) number
      (object_binding owned (import_call id api)) p key s NULL_loc (i2v 0 i32) w
      Htext Hne Hplain eq_refl with "Hapi Hp [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hout) "[$ Hw]".
    iExists out, after. iSplit; first done. destruct out; iFrame.
  Qed.
End Level.
