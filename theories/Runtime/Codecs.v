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
  (* Evidence about errors in this world. Even the implicit "strict"
     name may have been rebound to a handler that returns replacements. *)
  strict_handler : W -> codec -> option text -> Prop;
  encode_effect : codec -> option text -> O -> W -> api_result O E -> W -> Prop;
  decode_effect : codec -> option text -> text -> W -> api_result O E -> W -> Prop;
  copy_effect : buffer_kind -> text -> W -> api_result O E -> W -> Prop
}.
Arguments strings {W O E} _.
Arguments buffer {W O E} _.
Arguments strict_handler {W O E} _.
Arguments encode_effect {W O E} _.
Arguments decode_effect {W O E} _.
Arguments copy_effect {W O E} _.

Section Codecs.
  Context {W O E : Type}.
  Variable model : codec_model W O E.

  Let tm := strings model.

  Definition encodable scheme s := exists bytes, encoding_matches scheme s bytes.
  Definition decodable scheme bytes := exists s,
    valid_text s /\ encoding_matches scheme s bytes.

  (* ASCII and Latin-1 encoders bypass the registry on their default
     error path. The UTF encoders can consult it, even with errors=NULL.
     Valid input goes through unchanged regardless of handler choice. *)
  Definition encode_direct w scheme errors s bytes :=
    strict_handler model w scheme errors \/ encodable scheme s \/
      (errors = None /\ (scheme = ASCII \/ scheme = Latin1)) ->
    encoding_matches scheme s bytes.

  Definition encode_relation w scheme errors x s bytes :=
    match scheme with
    | UTF8 | Named None =>
        match utf8_cache tm w x with
        | Some saved => bytes = saved
        | None => encode_direct w scheme errors s bytes
        end
    | _ => encode_direct w scheme errors s bytes
    end.

  (* UTF-16 and UTF-32 decoding depends on byte order and an optional
     mark. Its decoding law lives in StatefulDecode. *)
  Definition decode_relation w scheme errors bytes s :=
    match scheme with
    | UTF16 | UTF32 => True
    | _ => strict_handler model w scheme errors \/ decodable scheme bytes ->
           encoding_matches scheme s bytes
    end.

  Definition encode scheme errors x s w out after :=
    encode_effect model scheme errors x w out after /\
    match out with
    | Returned result => exists bytes, buffer model Bytes after result = Some bytes /\
          encode_relation w scheme errors x s bytes
    | Raised _ => True
    end.

  Definition decode_call scheme errors bytes w out after :=
    decode_effect model scheme errors bytes w out after /\
    match out with
    | Returned result => exists s, string_view (strings model) after result s /\
          decode_relation w scheme errors bytes s
    | Raised _ => True
    end.

  Definition input_call kind bytes w out after :=
    match kind with
    | CopyBytes k => copy_effect model k bytes w out after /\
        match out with Returned result => buffer model k after result = Some bytes | Raised _ => True end
    | DecodeText scheme => decode_call scheme None bytes w out after
    end.

  Definition utf8_exact w x s :=
    existsb surrogate s = false \/
      (utf8_cache tm w x = None /\ strict_handler model w UTF8 None).

  Lemma encode_utf8_exact w x s bytes :
    string_view tm w x s -> utf8_exact w x s ->
    encode_relation w UTF8 None x s bytes -> encoding_matches UTF8 s bytes.
  Proof.
    intros [Hs _] Hexact. unfold utf8_exact in Hexact.
    unfold encode_relation. destruct (utf8_cache tm w x) as [saved|] eqn:Hcache.
    - intros ->. destruct Hexact as [Hplain|[Hbad _]]; [|discriminate].
      split; [assumption|]. exact (utf8_cache_plain tm w x s saved Hs Hcache Hplain).
    - intros H. apply H. destruct Hexact as [Hplain|[_ Hstrict]]; [|auto].
      right. left. exists (flat_map utf8_char s). split; [assumption|reflexivity].
  Qed.

  Lemma strict_utf8 x s w encoded mid bytes decoded after :
    string_view tm w x s -> utf8_exact w x s ->
    encode UTF8 None x s w (Returned encoded) mid ->
    buffer model Bytes mid encoded = Some bytes ->
    decode_call UTF8 None bytes mid (Returned decoded) after ->
    exists t, string_view tm after decoded t /\
      flat_map utf8_char s = flat_map utf8_char t.
  Proof.
    intros Hs Hexact [_ [bs [Hb Henc]]] Hb' [_ [t [Ht Hdec]]].
    assert (bs = bytes) by congruence. subst bs.
    pose proof (encode_utf8_exact _ _ _ _ Hs Hexact Henc) as Hbytes.
    assert (Hvalid : decodable UTF8 bytes) by (exists s; split; [exact (proj2 Hs)|assumption]).
    destruct (Hdec (or_intror Hvalid)) as [_ Ht'].
    exists t. split; [assumption|]. destruct Hbytes. congruence.
  Qed.
End Codecs.
