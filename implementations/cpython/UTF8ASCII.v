From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation StatefulDecode UTF8Parse.
Import ListNotations.
Local Open Scope Z_scope.

(* Each octet is a complete scalar. An optional consumed pointer does
   not change the parsed prefix or leave a pending suffix. *)
Lemma parsed_ascii req :
  initial req = None -> Forall ascii_range (input req) ->
  parsed U8 req = Some (input req, []).
Proof.
  destruct req as [bytes errors order counted]. cbn. intros -> Hbytes.
  change (scan (length bytes) U8 Native counted bytes = Some (bytes, [])).
  induction Hbytes as [|b tail [_ Hb] Htail IH]; [reflexivity|].
  cbn [length scan]. unfold read_next, read8. apply Z.ltb_lt in Hb.
  rewrite Hb. cbn [skipn]. rewrite IH. reflexivity.
Qed.

Definition ascii_written {O E} req (out : api_result O E) :=
  match out with
  | Returned _ => consumed req []
  | Raised _ => None
  end.

Section Effects.
  Context {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.

  (* Only effects need linking. The parser, successful view, consumed
     length and lack of a store on allocation failure are proved below. *)
  Definition ascii_decode_effect :=
    forall req w out after, initial req = None -> Forall ascii_range (input req) ->
      make_text (StatefulDecode.strings decoded) (input req) w out after ->
      StatefulDecode.decode_effect decoded U8 req w out (ascii_written req out) after.

  Definition ascii_codec_effect :=
    forall errors data w out after, Forall ascii_range data ->
      make_text (Codecs.strings ordinary) data w out after ->
      Codecs.decode_effect ordinary UTF8 errors data w out after.

  Lemma ascii_decode_call req w out after :
    ascii_decode_effect -> initial req = None -> Forall ascii_range (input req) ->
    build (StatefulDecode.strings decoded) (input req) w out after ->
    decode decoded U8 req w out (ascii_written req out) after.
  Proof.
    intros Heffect Hinitial Hbytes [Hmake Hview].
    split; [apply Heffect; assumption|].
    rewrite (parsed_ascii _ Hinitial Hbytes).
    destruct out as [x|err]; [|split; [exact I|left; reflexivity]].
    split.
    - unfold ascii_written, consumed. destruct (counted req); [|exact I].
      split; [reflexivity|]. unfold character_count. cbn. lia.
    - split.
      + intros Hcount. unfold ascii_written, consumed. rewrite Hcount. eauto.
      + exists (input req). auto.
  Qed.

End Effects.

Section Compatibility.
  Context {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.

  (* The final and incremental effects can share the same text
     constructor. No strict-handler assumption is required. *)
  Lemma ascii_shared_effect :
    ascii_decode_effect decoded -> ascii_codec_effect ordinary ->
    StatefulDecode.strings decoded = Codecs.strings ordinary ->
    ascii_decode_effect (shared_decoder ordinary decoded).
  Proof.
    intros Hdecoded Hordinary Hsame [data errors initial counted] w out after.
    cbn. intros -> Hbytes Hmake. destruct counted.
    - apply Hdecoded; [reflexivity|assumption|]. rewrite Hsame. assumption.
    - apply Hordinary; assumption.
  Qed.
End Compatibility.

(* Install construction effects only on ASCII UTF-8 requests.
   In particular the ordinary and stateful variants retain all of the
   base model's handler and string-view evidence. *)
Definition ascii_test data : {Forall ascii_range data} + {~ Forall ascii_range data}.
Proof.
  apply Forall_dec. intros n. unfold ascii_range.
  destruct (Z_le_dec 0 n), (Z_lt_dec n 128); [left|right|right|right]; lia.
Defined.

Section Profiles.
  Context {W O E : Type}.
  Variable decoded : decoder_model W O E.
  Variable ordinary : codec_model W O E.

  Definition ascii_decoder : decoder_model W O E :=
    {| StatefulDecode.strings := StatefulDecode.strings decoded;
       strict := strict decoded;
       StatefulDecode.decode_effect := fun enc req w out written after =>
         let original := StatefulDecode.decode_effect decoded enc req w out written after in
         match enc, initial req with
         | U8, None =>
             if ascii_test (input req) then
               make_text (StatefulDecode.strings decoded) (input req) w out after /\
               written = ascii_written req out
             else original
         | _, _ => original
         end |}.

  Definition ascii_codec : codec_model W O E :=
    {| Codecs.strings := Codecs.strings ordinary;
       buffer := buffer ordinary;
       strict_handler := strict_handler ordinary;
       encode_effect := encode_effect ordinary;
       Codecs.decode_effect := fun enc errors data =>
         match enc with
         | UTF8 => if ascii_test data then make_text (Codecs.strings ordinary) data
                   else Codecs.decode_effect ordinary enc errors data
         | _ => Codecs.decode_effect ordinary enc errors data
         end;
       copy_effect := copy_effect ordinary |}.

  Lemma ascii_decoder_effects : ascii_decode_effect ascii_decoder.
  Proof.
    intros req w out after Hinit Hbytes Hmake. cbn. rewrite Hinit.
    destruct (ascii_test (input req)); [split; [exact Hmake|reflexivity]|contradiction].
  Qed.

  Lemma ascii_codec_effects : ascii_codec_effect ascii_codec.
  Proof.
    intros errors data w out after Hbytes Hmake. cbn.
    destruct (ascii_test data); [exact Hmake|contradiction].
  Qed.

  Corollary ascii_shared_decoder :
    StatefulDecode.strings decoded = Codecs.strings ordinary ->
    ascii_decode_effect (shared_decoder ascii_codec ascii_decoder).
  Proof.
    intros H. exact (ascii_shared_effect ascii_decoder ascii_codec
      ascii_decoder_effects ascii_codec_effects H).
  Qed.
End Profiles.

Lemma ascii_codec_call {W O E} (ordinary : codec_model W O E) errors data w out after :
  ascii_codec_effect ordinary -> Forall ascii_range data ->
  build (Codecs.strings ordinary) data w out after ->
  decode_call ordinary UTF8 errors data w out after.
Proof.
  intros Heffect Hbytes [Hmake Hview]. split; [apply Heffect; assumption|].
  destruct out; [|exact I]. exists data. split; [exact Hview|]. intros _.
  pose proof (parsed_ascii (final_utf8 data errors) eq_refl Hbytes) as Hparse.
  assert (Hnonnegative : Forall (fun b => 0 <= b) data).
  { eapply Forall_impl; [|exact Hbytes]. intros b Hb. apply Hb. }
  apply (parse_utf8_complete _ _ _ Hnonnegative) in Hparse. tauto.
Qed.
