From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CharMap UTF8Roundtrip.
From SnakeEyes.Iris Require Import Contract ObjectCall Temporary UTF8Roundtrip.
From SnakeEyes.CAPI Require Import Unary Ternary CString Reference Binding ObjectCall
  Text Codecs CharMap WithTemporary.

Section Roundtrip.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition decode_api api :=
    decode_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  Lemma decode_api_equiv api :
    decode_api api ⊣⊢
    (□ ∀ p x w, receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗
        object_post runtime owned_ref (from_utf8 model x w) v }})%I.
  Proof.
    symmetry. exact (object_call_equiv runtime receiver owned_ref (call_ptr api) (from_utf8 model)).
  Qed.

  Lemma wp_default_call api p x w :
    conversion_spec model runtime receiver owned_ref FromBuffer api -∗
    receiver p x -∗ runtime w None -∗
    WP call_three api p (val_of_loc NULL_loc) NULL_loc {{ v, receiver p x ∗
      object_post runtime owned_ref (from_utf8 model x w) v }}.
  Proof.
    iIntros "Hapi Hp Hw".
    iPoseProof (run_default model runtime receiver encoding_name optional_cstring
      (adapter_entry owned_ref api) p (NULL_loc,1%Qp) NULL_loc x w
      with "Hapi Hp [] [] Hw") as "H"; [done|done|].
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & _ & _ & H)".
    iDestruct "H" as (after Hout) "[$ Hw]".
    rewrite object_post_equiv. iExists out, after. iSplit; first done.
    rewrite -result_reference_equiv. by iFrame.
  Qed.

  Lemma wp_roundtrip_calls client make decode drop p x s w :
    fntbl_entry client (with_temporary make decode drop) -∗
    encoder_spec cm runtime receiver owned_ref UTF8 make -∗ decode_api decode -∗
    decref_spec runtime owned_ref release drop -∗ object_loan receiver owned_ref wp_if_precond -∗
    text_arg tm receiver p w x s -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗
      object_post runtime owned_ref (roundtrip model release x s w) v }}.
  Proof.
    iIntros "Hfn Hmake Hdecode Hdrop Hloan Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_roundtrip model runtime receiver owned_ref pointer_value wp_if_precond
      release (projected_binding (call_ptr make) id) (projected_binding (call_ptr decode) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p x s w with "Hmake Hdecode Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_with_temporary client make decode drop p
      (roundtrip_post model runtime receiver owned_ref pointer_value release p x s w)
      with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Roundtrip.
