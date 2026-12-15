From Stdlib Require Import ZArith List Lia.
From SnakeEyes.Runtime Require Import Result Ssize Exception Errors ExceptionFields Text Codecs.
Import ListNotations.
Local Open Scope Z_scope.

Inductive error_kind := DecodeError | EncodeError | TranslateError.
Inductive attribute := Encoding | Input | Reason.
Inductive endpoint := Start | End.
Inductive invalid_attribute := Unset | WrongType.

(* Positions are clipped separately, even for reversed intervals and empty
   inputs. These are operations on byte counts or Unicode code-point counts. *)
Definition clip side size raw :=
  match side with
  | Start => Z.min (size - 1) (Z.max 0 raw)
  | End => Z.min size (Z.max 1 raw)
  end.

Lemma clip_empty raw : clip Start 0 raw = -1 /\ clip End 0 raw = 0.
Proof. unfold clip; lia. Qed.

Lemma clip_nonempty size raw :
  0 < size -> 0 <= clip Start size raw < size /\ 1 <= clip End size raw <= size.
Proof. unfold clip; lia. Qed.

Lemma clip_signed side size raw m :
  0 <= size <= m -> -(m + 1) <= clip side size raw <= m.
Proof. destruct side; unfold clip; lia. Qed.

Record unicode_error_model (W O E : Type) (m : Z) := {
  fields : field_model W O E;
  codecs : codec_model W O E;
  has_kind : W -> E -> error_kind -> Prop;
  member : attribute -> W -> E -> option O;
  position : endpoint -> W -> E -> py_ssize_t m;
  integer_value : W -> O -> option Z;
  attr_failure : attribute -> invalid_attribute -> W -> E -> W -> Prop;
  store_position : endpoint -> E -> py_ssize_t m -> W -> W -> Prop;
  store_reason : E -> O -> W -> W -> Prop;
  make_decode : text -> text -> py_ssize_t m -> py_ssize_t m -> text ->
                W -> api_result O E -> W -> Prop
}.
Arguments fields {W O E m} _.
Arguments codecs {W O E m} _.
Arguments has_kind {W O E m} _.
Arguments member {W O E m} _.
Arguments position {W O E m} _.
Arguments integer_value {W O E m} _.
Arguments attr_failure {W O E m} _.
Arguments store_position {W O E m} _.
Arguments store_reason {W O E m} _.
Arguments make_decode {W O E m} _.

Section UnicodeErrors.
  Context {W O E : Type} {m : Z}.
  Variable model : unicode_error_model W O E m.
  Let base := fields model.
  Let exns := view base.
  Let cm := codecs model.

  Definition error_instance kind w x e :=
    instance_of exns w x = Some e /\ has_kind model w e kind.

  (* Members can be deleted or assigned incompatible Python objects.
     Decode errors expect bytes in object. Every other getter expects str. *)
  Definition read_member kind attr w e : api_result (O * text) invalid_attribute :=
    match member model attr w e with
    | None => Raised Unset
    | Some obj =>
        let data := match kind, attr with
                    | DecodeError, Input => buffer cm Bytes w obj
                    | _, _ => payload (strings cm) w obj
                    end in
        match data with None => Raised WrongType | Some s => Returned (obj, s) end
    end.

  Definition project {A} kind attr (f : O -> text -> A) w e (out : api_result A E) after :=
    match read_member kind attr w e with
    | Returned (obj, data) => out = Returned (f obj data) /\ after = w
    | Raised why => exists ex, out = Raised ex /\ attr_failure model attr why w ex after
    end.

  Definition get_attr kind attr := project kind attr (fun obj _ => obj).

  Definition get_position kind side w e :=
    project kind Input (fun _ data =>
      clip side (character_count data) (ssize_value (position model side w e))) w e.

  (* Setting either position is a raw store. No validation of object and
     no call to a Python-level setter occurs, even on a subclass. *)
  Definition set_position kind side x e n w after :=
    store_position model side e n w after /\
    error_instance kind after x e /\
    position model side after e = n /\
    (forall other, other <> side -> position model other after e = position model other w e) /\
    args base after e = args base w e /\
    (forall attr, member model attr after e = member model attr w e) /\
    (forall attr, read_member kind attr after e = read_member kind attr w e).

  Lemma set_get_position kind side x e n w mid obj data out after :
    read_member kind Input w e = Returned (obj, data) ->
    set_position kind side x e n w mid ->
    get_position kind side mid e out after ->
    out = Returned (clip side (character_count data) (ssize_value n)) /\ after = mid.
  Proof.
    intros Hread (_ & _ & Hn & _ & _ & _ & Hmembers) H.
    unfold get_position, project in H. rewrite Hmembers, Hread, Hn in H. exact H.
  Qed.

  Lemma get_invalid_position kind side w e why out after :
    read_member kind Input w e = Raised why ->
    get_position kind side w e out after ->
    exists ex, out = Raised ex /\ attr_failure model Input why w ex after.
  Proof. intros Hbad H. unfold get_position, project in H. rewrite Hbad in H. exact H. Qed.

  (* Creation converts the encoding first. A handler may change the
     registry before conversion of the reason, so only constrain both
     fields unconditionally for well-formed byte strings. *)
  Definition decoded_utf8 w obj bytes :=
    exists s, string_view (strings cm) w obj s /\
              (decodable UTF8 bytes -> encoding_matches UTF8 s bytes).

  (* A reason string is decoded before the field is touched. The old
     reason may have a finalizer that calls back into the interpreter. *)
  Inductive set_reason (e : E) (bytes : text) (w : W) : api_result unit E -> W -> Prop :=
  | CannotDecode ex after : decode_call cm UTF8 None bytes w (Raised ex) after ->
      set_reason e bytes w (Raised ex) after
  | NewReason obj decoded mid after : decode_call cm UTF8 None bytes w (Returned obj) decoded ->
      store_reason model e obj decoded mid ->
      member model Reason mid e = Some obj ->
      (exists s, string_view (strings cm) mid obj s /\ decode_relation cm w UTF8 None bytes s) ->
      clear_effect (release_field base None) (member model Reason decoded e) mid after ->
      set_reason e bytes w (Returned tt) after.

  Definition created encoding bytes start stop reason after obj :=
    exists e enc data lo hi why,
      error_instance DecodeError after obj e /\
      member model Encoding after e = Some enc /\ decoded_utf8 after enc encoding /\
      member model Input after e = Some data /\ buffer cm Bytes after data = Some bytes /\
      member model Reason after e = Some why /\ decoded_utf8 after why reason /\
      position model Start after e = start /\ position model End after e = stop /\
      group_items exns after (args base after e) = Some [enc;data;lo;hi;why] /\
      integer_value model after lo = Some (ssize_value start) /\
      integer_value model after hi = Some (ssize_value stop).

  Definition create encoding bytes start stop reason w out after :=
    make_decode model encoding bytes start stop reason w out after /\
    match out with
    | Returned obj => created encoding bytes start stop reason after obj
    | Raised _ => True
    end.

  Lemma create_input encoding bytes start stop reason w obj after :
    create encoding bytes start stop reason w (Returned obj) after ->
    exists e data, error_instance DecodeError after obj e /\
      read_member DecodeError Input after e = Returned (data, bytes).
  Proof.
    intros [_ (e & enc & data & lo & hi & why & Hkind & _ & _ & Hobj & Hbytes & _)].
    exists e, data. split; [assumption|]. unfold read_member. rewrite Hobj, Hbytes. reflexivity.
  Qed.
End UnicodeErrors.
