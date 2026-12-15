From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Text Memory SurrogateEscape.
Require SnakeEyes.Runtime.PathConversion.
Local Open Scope Z_scope.

Inductive direction := ToWide | ToBytes.
Inductive result := Converted (data : text) | NoMemory | BadSequence (index : nat).
Inductive configuration :=
  | Utf8Mode
  | HostLocale (convert : direction -> text -> result -> Prop).

Definition domain op := match op with ToWide => RawDomain | ToBytes => MemDomain end.
Definition opposite op := match op with ToWide => ToBytes | ToBytes => ToWide end.

Definition input_ok op :=
  match op with
  | ToWide => Forall octet
  | ToBytes => Forall (fun c => 0 < c <= 1114111)
  end.

Definition utf8 op input :=
  match op with
  | ToWide => Converted (decode input)
  | ToBytes =>
      match invalid input with
      | None => Converted (flat_map PathConversion.fs_char input)
      | Some index => BadSequence index
      end
  end.

(* The UTF-8 path can fail either during initial allocation or when
   shrinking the encoded buffer. Other locale implementations supply
   their own conversion relation. Neither API raises a Python error. *)
Definition convert config op input out :=
  (match config with
   | Utf8Mode => out = NoMemory \/ out = utf8 op input
   | HostLocale rules => rules op input out
   end) /\
  match out with
  | Converted data => input_ok (opposite op) data
  | NoMemory => True
  | BadSequence i => (i < length input)%nat
  end.

(* The output slot means a length on decode and an error position on
   encode. The maximum size_t represents (size_t)-1. *)
Definition reported maximum op out :=
  match op,out with
  | ToWide, Converted data => character_count data
  | ToWide, BadSequence _ => maximum - 1
  | ToBytes, BadSequence i => Z.of_nat i
  | _, _ => maximum
  end.

Lemma decode_success data wide :
  convert Utf8Mode ToWide data (Converted wide) ->
  wide = decode data /\ input_ok ToBytes wide.
Proof.
  intros [[H|H] Hok]; [discriminate|]. simpl in H. injection H as ->. auto.
Qed.

Lemma encode_after_decode data out :
  input_ok ToWide data -> convert Utf8Mode ToBytes (decode data) out ->
  out = NoMemory \/ out = Converted data.
Proof.
  intros Hdata [H _]. destruct (roundtrip _ Hdata) as [_ [Hvalid Hbytes]].
  unfold utf8 in H. rewrite Hvalid,Hbytes in H. assumption.
Qed.

Lemma invalid_position data i :
  convert Utf8Mode ToBytes data (BadSequence i) ->
  exists before c rest, data = before ++ c :: rest /\ length before = i /\
    invalid before = None /\ accepted c = false.
Proof.
  intros [[H|H] _]; [discriminate|]. unfold utf8 in H.
  destruct (invalid data) eqn:Hi; [|discriminate]. injection H as ->. now apply first_invalid.
Qed.
