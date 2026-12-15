From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StringFormat.
Import ListNotations.
Local Open Scope Z_scope.

Inductive kind := Unicode | ByteString.

(* In CPython's bytes formatter, precision zero is also the sentinel
   for absent precision. Positive precisions still count bytes. *)
Definition byte_output pat value :=
  match precision pat with
  | Some 0 => prefix pat ++ value ++ suffix pat
  | _ => bytes pat value
  end.

Example distinct_zero_precision :
  let pat := Template [60] (Some 0) [62] in
  unicode pat [65] = [60;62] /\ byte_output pat [65] = [60;65;62].
Proof. split; reflexivity. Qed.

Example split_encoding :
  let pat := Template [] (Some 2) [] in
  unicode pat [240;159;144;141] = [65533] /\
  byte_output pat [240;159;144;141] = [240;159].
Proof. split; reflexivity. Qed.

Section Formatting.
  Context {W O E : Type}.
  Variable m : codec_model W O E.

  Definition construct which pat value : effect W O E :=
    match which with
    | Unicode => Text.build (strings m) (unicode pat value)
    | ByteString => input_call m (CopyBytes Bytes) (byte_output pat value)
    end.

  Definition contents which pat value w obj :=
    match which with
    | Unicode => string_view (strings m) w obj (unicode pat value)
    | ByteString => buffer m Bytes w obj = Some (byte_output pat value)
    end.

  Lemma built which pat value w obj after :
    construct which pat value w (Returned obj) after ->
    contents which pat value after obj.
  Proof. destruct which; intros [_ H]; exact H. Qed.

  Lemma literal_bytes value w obj after :
    construct ByteString plain value w (Returned obj) after ->
    buffer m Bytes after obj = Some value.
  Proof.
    intros H. apply built in H. unfold contents, byte_output in H.
    change (buffer m Bytes after obj = Some (bytes plain value)) in H.
    now rewrite plain_bytes in H.
  Qed.

  Lemma literal_unicode value w obj after :
    construct Unicode plain value w (Returned obj) after ->
    string_view (strings m) after obj (replace_utf8 value).
  Proof.
    intros H. apply built in H. unfold contents in H.
    now rewrite plain_unicode in H.
  Qed.
End Formatting.
