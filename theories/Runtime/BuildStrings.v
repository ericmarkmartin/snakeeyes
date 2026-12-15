From Stdlib Require Import List ZArith Bool ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs WideText UTF8Roundtrip.
Local Open Scope Z_scope.

Inductive kind := UTF8String | NullableString | UnicodeAlias | ByteString | WideString.
Record input := Input {
  format_kind : kind;
  count : option Z;
  data : option text
}.

Definition spelling (a : input) : text :=
  (match format_kind a with
   | UTF8String => 115 | NullableString => 122 | UnicodeAlias => 85
   | ByteString => 121 | WideString => 117
   end) :: (match count a with None => [] | Some _ => [35] end).

(* The # form consumes one size even when the pointer is null.
   Every negative size selects a terminator scan. The data excludes
   that terminator. The profile requires a representable scan length. *)
Definition scan (n : option Z) :=
  match n with None => true | Some v => v <? 0 end.

Definition valid (maximum : Z) (a : input) :=
  match data a with
  | None => True
  | Some s =>
      if scan (count a) then ~ List.In 0 s /\ character_count s <= maximum
      else count a = Some (character_count s)
  end.

Lemma explicit k s n maximum :
  0 <= n ->
  valid maximum (Input k (Some n) (Some s)) <-> n = character_count s.
Proof.
  intros Hn. apply Z.ltb_ge in Hn. rewrite /valid /= Hn. split; congruence.
Qed.

Lemma negative k s n maximum :
  n < 0 -> valid maximum (Input k (Some n) (Some s)) <->
    valid maximum (Input k None (Some s)).
Proof. intros Hn. apply Z.ltb_lt in Hn. by rewrite /valid /= Hn. Qed.

Section Conversion.
  Context {W O E : Type}.
  Variable cm : codec_model W O E.
  Variable wm : wide_model W O E.
  Variable none : O.

  Definition convert (a : input) : effect W O E :=
    match data a with
    | None => succeed none
    | Some s =>
        match format_kind a with
        | ByteString => input_call cm (CopyBytes Bytes) s
        | WideString => from_text wm s
        | _ => input_call cm (DecodeText UTF8) s
        end
    end.

  Lemma null k n w out after :
    convert (Input k n None) w out after <-> out = Returned none /\ after = w.
  Proof. done. Qed.

  Lemma bytes_exact s n w x after :
    convert (Input ByteString n (Some s)) w (Returned x) after ->
    buffer cm Bytes after x = Some s.
  Proof. by intros [_ H]. Qed.

  Lemma wide_exact s n w x after :
    convert (Input WideString n (Some s)) w (Returned x) after ->
    string_view (WideText.strings wm) after x s.
  Proof.
    rewrite /convert /= /from_text. destruct (forallb _ _).
    - by intros [_ H].
    - by intros (e & Hbad & _).
  Qed.

  Definition utf8 k :=
    match k with UTF8String | NullableString | UnicodeAlias => True | _ => False end.

  Theorem utf8_exact k n s w x after :
    utf8 k -> valid_text s -> existsb surrogate s = false ->
    convert (Input k n (Some (flat_map utf8_char s))) w (Returned x) after ->
    string_view (Codecs.strings cm) after x s.
  Proof.
    intros Hk Hv Hplain. have Hdata : encoding_matches UTF8 s (flat_map utf8_char s) by done.
    have Hroute : convert (Input k n (Some (flat_map utf8_char s))) =
                  decode_call cm UTF8 None (flat_map utf8_char s) by destruct k.
    rewrite Hroute. intros [_ (t & Ht & Hrel)].
    have Hd : decodable UTF8 (flat_map utf8_char s) by exists s.
    have -> : s = t := utf8_unique s t _ Hv (proj2 Ht) Hdata (Hrel (or_intror Hd)). done.
  Qed.

  Theorem strict_invalid k n bytes w out after :
    utf8 k -> strict_handler cm w UTF8 None -> ~ decodable UTF8 bytes ->
    convert (Input k n (Some bytes)) w out after -> exists e, out = Raised e.
  Proof.
    intros Hk Hstrict Hbad.
    have Hroute : convert (Input k n (Some bytes)) = decode_call cm UTF8 None bytes by destruct k.
    rewrite Hroute. destruct out as [x|e]; last by intros; exists e.
    intros [_ (s & Hs & Hrel)]. exfalso. apply Hbad.
    exists s. split; first exact (proj2 Hs). by apply Hrel; left.
  Qed.
End Conversion.
