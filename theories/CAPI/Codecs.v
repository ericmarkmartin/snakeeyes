From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall.
Require SnakeEyes.Iris.Codecs.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ternary CString Reference
  Ssize Binding ObjectCall Text.

Definition encode_expr api (a : loc * loc * loc) :=
  call_three api a.1.1 (val_of_loc a.1.2) a.2.
Definition decode_expr api (a : loc * val * loc) := call_three api a.1.1 a.1.2 a.2.
Definition named_expr (api : loc) (a : loc * val * loc * loc) :=
  let '(p,i,q,r) := a in Call (Val api) [Val p; Val i; Val q; Val r].

Section Codecs.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition encoder_spec scheme api :=
    Iris.Codecs.encoder_spec model runtime receiver scheme
      (object_binding owned_ref (call_ptr api)).

  Definition named_encoder_spec api :=
    Iris.Codecs.named_encoder_spec model runtime receiver optional_cstring
      (object_binding owned_ref (encode_expr api)).

  Definition locale_encoder_spec api :=
    Iris.Codecs.locale_encoder_spec model runtime receiver optional_cstring
      (object_binding owned_ref (pair_expr api)).

  Definition unsized_spec kind api :=
    Iris.Codecs.unsized_spec model runtime cstring kind
      (object_binding owned_ref (call_ptr api)).

  (* Sized constructors accept initialized input, including embedded NUL.
     Passing NULL for uninitialized storage needs a separate contract. *)
  Definition sized_input_spec kind api :=
    Iris.Codecs.sized_input_spec model runtime byte_buffer index_value kind
      (object_binding owned_ref (λ a : loc * val, call_index api a.1 a.2)).

  Definition source := Iris.Codecs.source cstring byte_buffer.

  Definition decoder_spec scheme api :=
    Iris.Codecs.decoder_spec model runtime cstring byte_buffer optional_cstring index_value
      scheme (object_binding owned_ref (decode_expr api)).

  Definition locale_decoder_spec api :=
    Iris.Codecs.locale_decoder_spec model runtime cstring optional_cstring
      (object_binding owned_ref (pair_expr api)).

  Definition named_decoder_spec api :=
    Iris.Codecs.named_decoder_spec model runtime byte_buffer optional_cstring index_value
      (object_binding owned_ref (named_expr api)).

  Lemma encoder_spec_equiv scheme api :
    encoder_spec scheme api ⊣⊢
    (□ ∀ p x s w, ⌜string_view (strings model) w x s⌝ -∗ receiver p x -∗ runtime w None -∗
      WP call_ptr api p {{ v, receiver p x ∗
        object_post runtime owned_ref (encode model scheme None x s w) v }})%I.
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p x s w Hs) "Hp Hw".
      iPoseProof ("Hapi" $! p x s w with "[Hp] Hw") as "H"; first by iFrame.
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hout) "[$ Hw]".
      rewrite object_post_equiv. iExists out, after. iSplit; first done.
      rewrite -result_reference_equiv. by iFrame.
    - iIntros "#Hapi !>" (p x s w) "[Hp %Hs] Hw".
      iPoseProof ("Hapi" $! p x s w with "[//] Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
      iEval (rewrite object_post_equiv) in "H".
      iDestruct "H" as (out after Hout) "H".
      iEval (rewrite -result_reference_equiv) in "H".
      iDestruct "H" as "[Href Hw]". iExists out. iFrame "Href". iExists after. by iFrame.
  Qed.

  Lemma wp_invalid_utf8 api p i q data errors w :
    val_to_Z i ssize_t = Some (character_count data) -> ~ decodable UTF8 data ->
    strict_handler model w UTF8 errors ->
    decoder_spec UTF8 api -∗ byte_buffer p data -∗ optional_cstring q errors -∗ runtime w None -∗
    WP call_three api p i q {{ v, byte_buffer p data ∗ optional_cstring q errors ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜decode_call model UTF8 errors data w (Raised e) after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hi Hbad Hstrict) "Hapi Hp Hq Hw".
    iPoseProof (Iris.Codecs.run_invalid_utf8 model runtime cstring byte_buffer optional_cstring
      index_value (object_binding owned_ref (decode_expr api)) p i q data errors w Hi Hbad Hstrict
      with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (out) "(Href & $ & $ & H)".
    iDestruct "H" as (e after [-> Hout]) "Hw". iFrame "Href". iExists e, after. by iFrame.
  Qed.
End Codecs.
