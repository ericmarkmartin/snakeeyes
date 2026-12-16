From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StatefulDecode UTF8Parse.
From SnakeEyes.CAPI Require Import Unary CString Reference Ssize ObjectCall Codecs.
Require SnakeEyes.CAPI.StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeSized UnicodeString UnicodeWorker UnicodeApi.
Require SnakeEyes.Examples.Codecs.Code SnakeEyes.Examples.Codecs.Proof.
Require SnakeEyes.Examples.Names.Code.
Require SnakeEyes.Examples.Stateful.Code SnakeEyes.Examples.Stateful.Proof.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation worker := (utf8_worker decoded runtime owned).
  Local Notation s8 := (CAPI.StatefulDecode.Stateful U8).

  Theorem wp_client_stateful_utf8 client api core :
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗ worker core -∗
    CAPI.StatefulDecode.decoder_spec decoded runtime owned s8 client.
  Proof.
    iIntros "Hfn Hapi Hcore". iApply (Examples.Stateful.Proof.wp_client _ _ _ s8 with "Hfn").
    by iApply (wp_stateful_utf8 with "Hapi Hcore").
  Qed.

  (* Two bytes of a four-byte scalar remain after the ASCII prefix.
     CPython forwards the non-NULL consumed slot only on this route. *)
  Corollary wp_client_utf8_prefix client api core a saved w :
    let req := Request [65;240;159] None None true in
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗ worker core -∗
    CAPI.StatefulDecode.supplied s8 a saved req -∗ runtime w None -∗
    WP CAPI.StatefulDecode.call_decoder s8 client a {{ v, ∃ out written after,
      CAPI.StatefulDecode.restored a saved req None written ∗ new_ref_result runtime owned out after v ∗
      ⌜match out with
       | Returned obj => string_view (StatefulDecode.strings decoded) after obj [65] ∧ written = Some 1
       | Raised _ => written = None ∨ written = Some 1
       end⌝ }}.
  Proof.
    intros req. iIntros "Hfn Hapi Hcore Ha Hw".
    iApply (Examples.Stateful.Proof.wp_utf8_prefix with "Hfn [Hapi Hcore] Ha Hw").
    by iApply (wp_stateful_utf8 with "Hapi Hcore").
  Qed.

  Theorem wp_client_decode_utf8 client api stateful core :
    shared_utf8 decoded ordinary ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_decode_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8 stateful) -∗
    fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) -∗ worker core -∗
    decoder_spec ordinary runtime owned UTF8 client.
  Proof.
    iIntros (Hshared) "Hfn Hapi Hstate Hcore".
    iApply (Examples.Codecs.Proof.wp_decoder _ _ _ Examples.Codecs.Proof.D8 with "Hfn").
    iApply (wp_utf8_decode with "Hapi"). by iApply (wp_final_utf8 with "Hstate Hcore").
  Qed.

  Theorem wp_client_sized_unicode e client api core :
    shared_utf8 decoded ordinary ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_sized_unicode api) -∗
    fntbl_entry api (sized_body e) -∗
    fntbl_entry (us_decode e) (impl_PyUnicode_DecodeUTF8Stateful core) -∗ worker core -∗
    sized_input_spec ordinary runtime owned (DecodeText UTF8) client.
  Proof.
    iIntros (Hshared) "Hfn Hapi Hstate Hcore".
    iApply (Examples.Codecs.Proof.wp_sized _ _ _ Examples.Codecs.Proof.AsUnicode with "Hfn").
    iApply (wp_utf8_sized with "Hapi"). by iApply (wp_final_utf8 with "Hstate Hcore").
  Qed.

  Theorem wp_client_unicode_bounded e client api core p data w :
    shared_utf8 decoded ordinary -> character_count data ≤ max_int i64 ->
    fntbl_entry client (Examples.Names.Code.impl_client_unicode api) -∗
    fntbl_entry api (unicode_string_body e) -∗ strlen_spec (str_length e) -∗
    fntbl_entry (str_stateful e) (impl_PyUnicode_DecodeUTF8Stateful core) -∗ worker core -∗
    cstring p data -∗ runtime w None -∗ WP call_ptr client p {{ v,
      cstring p data ∗ object_post runtime owned (decode_call ordinary UTF8 None data w) v }}.
  Proof.
    iIntros (Hshared Hfits) "Hfn Hapi Hlen Hstate Hcore Hp Hw".
    iApply (wp_forward_ptr with "Hfn").
    iApply (wp_utf8_string_bounded _ _ _ _ _ _ _ _ Hfits
      with "Hapi Hlen [Hstate Hcore] Hp Hw").
    by iApply (wp_final_utf8 with "Hstate Hcore").
  Qed.
End Clients.
