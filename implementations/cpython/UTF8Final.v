From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation.
From SnakeEyes.CAPI Require Import Unary Ternary Indexed CString Reference.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeDecode UnicodeSized UnicodeString
  UnicodeApi UTF8Frame UTF8ASCII UTF8Build.
Require SnakeEyes.Examples.Codecs.Code SnakeEyes.Examples.Names.Code.

Local Open Scope Z_scope.

Section Final.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable ordinary : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation support := (ascii_support (strings ordinary) runtime owned).
  Local Notation post := (object_post runtime owned).
  Local Notation decode := (decode_call ordinary UTF8).

  Lemma wp_ascii_final e stateful core rt p iv q data errors w :
    ascii_codec_effect ordinary -> Forall ascii_range data ->
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ support e rt p iv data w -∗
    byte_buffer p data -∗ optional_cstring q errors -∗ runtime w None -∗
    WP stateful_call stateful p iv q NULL_loc {{ v, byte_buffer p data ∗
      optional_cstring q errors ∗ post (decode errors data w) v }}.
  Proof.
    iIntros (Heffect Hbytes Hi) "Hstate Hcore Huse Hp Hq Hw".
    iApply (wp_PyUnicode_DecodeUTF8Stateful _ _ _ _ _ _ _ _ Hi with "Hstate").
    iPoseProof (wp_utf8_build _ _ _ e core rt p iv q NULL_loc None data w Hi Hbytes
      with "Hcore Huse Hp [] Hw") as "Hrun"; first done.
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ H]". iFrame "Hq".
    iDestruct "H" as (out after Hbuild) "[_ Href]".
    iExists out, after. iFrame "Href". iPureIntro. by apply ascii_codec_call.
  Qed.

  (* The actual length argument may come from strlen and a signed cast.
     Only support for the known data and the cast result is needed. *)
  Definition ascii_input e stateful core rt p data w :=
    (fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) ∗
     fntbl_entry core (utf8_body e) ∗
     ∀ iv, ⌜val_to_Z iv ssize_t = Some (character_count data)⌝ -∗ support e rt p iv data w)%I.

  Lemma ascii_input_final e stateful core rt p data w :
    ascii_codec_effect ordinary -> Forall ascii_range data ->
    ascii_input e stateful core rt p data w -∗
    utf8_input ordinary runtime owned stateful p data w.
  Proof.
    iIntros (Heffect Hbytes) "(Hstate & Hcore & Huse)". iIntros (iv Hi) "Hp Hw".
    iPoseProof (wp_ascii_final e stateful core rt p iv NULL_loc data None w
      Heffect Hbytes Hi with "Hstate Hcore (Huse [//]) Hp [] Hw") as "Hrun"; first done.
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & _ & $)".
  Qed.

  Theorem wp_client_ascii_decode e client api stateful core rt p iv q data errors w :
    ascii_codec_effect ordinary -> Forall ascii_range data ->
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_decode_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8 stateful) -∗
    fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ support e rt p iv data w -∗
    byte_buffer p data -∗ optional_cstring q errors -∗ runtime w None -∗
    WP call_three client p iv q {{ v, byte_buffer p data ∗
      optional_cstring q errors ∗ post (decode errors data w) v }}.
  Proof.
    iIntros (Heffect Hbytes Hi) "Hclient Hapi Hstate Hcore Huse Hp Hq Hw".
    iApply (wp_forward_three client api (IntOp ssize_t) with "Hclient");
      [exact (val_to_Z_length _ _ _ Hi)|exact (mem_cast_id_int _ _ _ Hi)|].
    iApply (wp_PyUnicode_DecodeUTF8 _ _ _ _ _ _ _ Hi with "Hapi").
    by iApply (wp_ascii_final with "Hstate Hcore Huse Hp Hq Hw").
  Qed.

  Theorem wp_client_ascii_sized e u client api core rt p iv data w :
    ascii_codec_effect ordinary -> Forall ascii_range data ->
    val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_sized_unicode api) -∗
    fntbl_entry api (sized_body u) -∗ ascii_input e (us_decode u) core rt p data w -∗
    byte_buffer p data -∗ runtime w None -∗
    WP call_index client p iv {{ v, byte_buffer p data ∗ post (decode None data w) v }}.
  Proof.
    iIntros (Heffect Hbytes Hi) "Hclient Hapi Huse Hp Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hi with "Hclient").
    iApply (wp_utf8_sized_once _ _ _ _ _ _ _ _ _ Hi with "Hapi [Huse] Hp Hw").
    by iApply (ascii_input_final with "Huse").
  Qed.

  Theorem wp_client_ascii_terminated e u client api core rt p data w :
    ascii_codec_effect ordinary -> Forall ascii_range data ->
    character_count data ≤ max_int i64 ->
    fntbl_entry client (Examples.Names.Code.impl_client_unicode api) -∗
    fntbl_entry api (unicode_string_body u) -∗ strlen_spec (str_length u) -∗
    ascii_input e (str_stateful u) core rt p data w -∗
    cstring p data -∗ runtime w None -∗
    WP call_ptr client p {{ v, cstring p data ∗ post (decode None data w) v }}.
  Proof.
    iIntros (Heffect Hbytes Hfits) "Hclient Hapi Hlen Huse Hp Hw".
    iApply (wp_forward_ptr with "Hclient").
    iApply (wp_utf8_string_once with "Hapi Hlen [Huse] [] Hp Hw").
    - by iApply (ascii_input_final with "Huse").
    - iIntros (Hlarge). lia.
  Qed.
End Final.
