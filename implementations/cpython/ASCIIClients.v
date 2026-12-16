From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Representation Codecs StatefulDecode.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.CAPI Require Import Unary Ternary CString Reference ObjectCall StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeString UnicodeApi UTF8Frame
  UTF8ASCII UTF8Decode UTF8Clients UTF8Final ASCIIBuffer ASCIIBuild.
Require SnakeEyes.Examples.Codecs.Code SnakeEyes.Examples.Names.Code
  SnakeEyes.Examples.Stateful.Code.

Local Open Scope Z_scope.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Theorem run_client_utf8_storage (decoded : decoder_model W O E)
      e copy client api core rt a saved req w :
    Forall ascii_range (input req) ->
    fntbl_entry client (Examples.Stateful.Code.impl_client_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ storage_limit (source_ptr a) (input req) -∗
    storage_support (StatefulDecode.strings decoded) runtime owned e copy rt
      (source_ptr a) (count a) (input req) w -∗
    supplied (Stateful U8) a saved req -∗ runtime w None -∗
    run (object_binding owned (call_decoder (Stateful U8) client)) a
      (utf8_decoded (ascii_decoder decoded) runtime a saved req w).
  Proof.
    iIntros (Hall) "Hclient Hapi Hcore Hlimit Hsupport [%Hlayout Ha] Hw".
    have Hi := proj1 (proj2 Hlayout).
    iApply (run_client_utf8_ascii decoded runtime owned e client api core rt a saved req w Hall
      with "Hclient Hapi Hcore [Hsupport Hlimit] [Ha] Hw"); last by iFrame.
    by iApply (storage_support_ascii _ _ _ _ _ _ _ _ _ _ Hi Hall with "Hlimit Hsupport").
  Qed.

  Variable ordinary : codec_model W O E.
  Local Notation support := (storage_support (Codecs.strings ordinary) runtime owned).
  Local Notation post := (object_post runtime owned).
  Local Notation decode := (decode_call (ascii_codec ordinary) UTF8).

  Theorem wp_client_decode_storage e copy client api stateful core rt p iv q data errors w :
    Forall ascii_range data -> val_to_Z iv ssize_t = Some (character_count data) ->
    fntbl_entry client (Examples.Codecs.Code.impl_client_decode_utf8 api) -∗
    fntbl_entry api (impl_PyUnicode_DecodeUTF8 stateful) -∗
    fntbl_entry stateful (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗ storage_limit p data -∗
    support e copy rt p iv data w -∗ byte_buffer p data -∗
    optional_cstring q errors -∗ runtime w None -∗
    WP call_three client p iv q {{ v, byte_buffer p data ∗
      optional_cstring q errors ∗ post (decode errors data w) v }}.
  Proof.
    iIntros (Hall Hi) "Hclient Hapi Hstate Hcore Hlimit Hsupport Hp Hq Hw".
    iApply (wp_client_ascii_decode (ascii_codec ordinary) runtime owned e client api stateful
      core rt p iv q data errors w (ascii_codec_effects ordinary) Hall Hi
      with "Hclient Hapi Hstate Hcore [Hsupport Hlimit] Hp Hq Hw").
    by iApply (storage_support_ascii _ _ _ _ _ _ _ _ _ _ Hi Hall with "Hlimit Hsupport").
  Qed.

  (* The client provides just the NUL terminator. For this residue
     class that is enough to justify the last native word test. *)
  Theorem wp_client_terminated_storage e copy u client api core rt p data w :
    Forall ascii_range data -> character_count data ≤ max_int i64 ->
    (p.2 + character_count data) mod 8 = 7 ->
    fntbl_entry client (Examples.Names.Code.impl_client_unicode api) -∗
    fntbl_entry api (unicode_string_body u) -∗ strlen_spec (str_length u) -∗
    fntbl_entry (str_stateful u) (impl_PyUnicode_DecodeUTF8Stateful core) -∗
    fntbl_entry core (utf8_body e) -∗
    (∀ iv, ⌜val_to_Z iv i64 = Some (character_count data)⌝ -∗ support e copy rt p iv data w) -∗
    cstring p data -∗ runtime w None -∗
    WP call_ptr client p {{ v, cstring p data ∗ post (decode None data w) v }}.
  Proof.
    iIntros (Hall Hfits Hmod) "Hclient Hapi Hlen Hstate Hcore Hsupport Hp Hw".
    iDestruct (scan_terminated _ _ Hmod with "Hp") as "#Hlimit".
    iApply (wp_client_ascii_terminated (ascii_codec ordinary) runtime owned e u client api
      core rt p data w (ascii_codec_effects ordinary) Hall Hfits
      with "Hclient Hapi Hlen [Hstate Hcore Hsupport] Hp Hw").
    iFrame "Hstate Hcore". iIntros (iv Hi).
    iApply (storage_support_ascii _ _ _ _ copy _ _ _ _ _ Hi Hall with "[] (Hsupport [//])").
    by iApply (storage_limit_scan with "Hlimit").
  Qed.
End Clients.
