From Stdlib Require Import List ZArith Bool.
From SnakeEyes.Runtime Require Import Result Text.
Import ListNotations.
Local Open Scope Z_scope.

Inductive codec := ASCII | Latin1 | UTF7 | UTF8 | UTF16 | UTF32
                 | Escape | RawEscape | Filesystem | Locale | Named (encoding : option text).
Inductive buffer_kind := Bytes | ByteArray.
Inductive input_kind := CopyBytes (kind : buffer_kind) | DecodeText (encoding : codec).

Definition le16 n := [n mod 256; n / 256].
Definition le32 n := le16 (n mod 65536) ++ le16 (n / 65536).
Definition utf16_char n :=
  if n <? 65536 then le16 n else
    let offset := n - 65536 in
    le16 (55296 + offset / 1024) ++ le16 (56320 + offset mod 1024).

(* Encoders on the little-endian target include the byte order mark.
   For strict decoders, constrain the returned text by its re-encoding. *)
Definition encoding_matches scheme (s bytes : text) :=
  match scheme with
  | ASCII => Forall (fun c => c < 128) s /\ bytes = s
  | Latin1 => Forall (fun c => c < 256) s /\ bytes = s
  | UTF8 | Named None => existsb surrogate s = false /\ bytes = flat_map utf8_char s
  | UTF16 => existsb surrogate s = false /\ bytes = [255;254] ++ flat_map utf16_char s
  | UTF32 => existsb surrogate s = false /\ bytes = [255;254;0;0] ++ flat_map le32 s
  | _ => True
  end.

Example utf16_non_bmp : encoding_matches UTF16 [128013] [255;254;61;216;13;220].
Proof. split; reflexivity. Qed.

Record codec_model (W O E : Type) := {
  strings : text_model W O E;
  buffer : buffer_kind -> W -> O -> option text;
  encode_effect : codec -> option text -> O -> W -> api_result O E -> W -> Prop;
  decode_effect : codec -> option text -> text -> W -> api_result O E -> W -> Prop;
  copy_effect : buffer_kind -> text -> W -> api_result O E -> W -> Prop
}.
Arguments strings {W O E} _.
Arguments buffer {W O E} _.
Arguments encode_effect {W O E} _.
Arguments decode_effect {W O E} _.
Arguments copy_effect {W O E} _.

Section Codecs.
  Context {W O E : Type}.
  Variable model : codec_model W O E.

  Definition relation scheme (errors : option text) s bytes :=
    match errors with None => encoding_matches scheme s bytes | Some _ => True end.

  Definition encode scheme errors x s w out after :=
    encode_effect model scheme errors x w out after /\
    match out with
    | Returned result => exists bytes, buffer model Bytes after result = Some bytes /\
          relation scheme errors s bytes
    | Raised _ => True
    end.

  Definition decode_call scheme errors bytes w out after :=
    decode_effect model scheme errors bytes w out after /\
    match out with
    | Returned result => exists s, string_view (strings model) after result s /\
          relation scheme errors s bytes
    | Raised _ => True
    end.

  Definition input_call kind bytes w out after :=
    match kind with
    | CopyBytes k => copy_effect model k bytes w out after /\
        match out with Returned result => buffer model k after result = Some bytes | Raised _ => True end
    | DecodeText scheme => decode_call scheme None bytes w out after
    end.

  Lemma strict_utf8 x s w encoded mid bytes decoded after :
    encode UTF8 None x s w (Returned encoded) mid ->
    buffer model Bytes mid encoded = Some bytes ->
    decode_call UTF8 None bytes mid (Returned decoded) after ->
    exists t, string_view (strings model) after decoded t /\
      flat_map utf8_char s = flat_map utf8_char t.
  Proof.
    intros [_ [bs [Hb [_ Hs]]]] Hb' [_ [t [Ht [_ Hbytes]]]].
    exists t. split; [exact Ht | congruence].
  Qed.
End Codecs.
