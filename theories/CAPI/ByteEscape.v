From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ByteEscape.
From SnakeEyes.Iris Require Import Contract ByteEscape.
From SnakeEyes.CAPI Require Import CString Reference ObjectCall.
Require SnakeEyes.CAPI.CharMap.

Section ByteEscape.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : escape_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned_ref : loc -> O -> iProp Σ.

  (* The last two parameters are ABI-only. No read permission on the
     unused recoding name is necessary. *)
  Definition decoder (api : loc) (unicode : val) (recode : loc) :
      binding Σ (loc * val * (loc * Qp)) (api_result O E) :=
    object_binding owned_ref (λ p : loc * val * (loc * Qp),
      Call (Val api) [Val p.1.1; Val p.1.2; Val p.2.1; Val unicode; Val recode]).

  Definition escape_spec (api : loc) : iProp Σ :=
    (□ ∀ unicode n recode, ⌜val_to_Z unicode ssize_t = Some n⌝ -∗
       decode_spec model runtime CharMap.byte_input optional_cstring_fraction
         (decoder api unicode recode))%I.

  Lemma wp_parsed api p size input data alert w :
    unescape Strict input = Parsed data alert ->
    escape_spec api -∗ CharMap.byte_input (p,size) input -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val size; Val NULL_loc; Val (i2v 0 ssize_t); Val NULL_loc]
      {{ v, CharMap.byte_input (p,size) input ∗
            object_post runtime owned_ref (yields model data) v }}.
  Proof.
    iIntros (Hparse) "#Hapi Hp Hw".
    iPoseProof ("Hapi" $! (i2v 0 ssize_t) 0 NULL_loc with "[]") as "Hstrict"; first done.
    iPoseProof (run_parsed model runtime CharMap.byte_input optional_cstring_fraction
      (decoder api (i2v 0 ssize_t) NULL_loc) (p,size) (NULL_loc,1%Qp) input None data alert w
      Hparse with "Hstrict Hp [] Hw") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & _ & H)".
    iDestruct "H" as (after) "[Hw %Hout]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.
End ByteEscape.
