From Stdlib Require Import List ZArith Lia.
From SnakeEyes.Runtime Require Import Result Ssize Slices Text Codecs Representation
  Errors ExceptionFields UnicodeErrors.
Import ListNotations.
Local Open Scope Z_scope.

Inductive handler := Strict | Ignore | Replace | XMLRef | Backslash | Name.

Definition supports_error op kind :=
  match op, kind with
  | (XMLRef | Name), EncodeError => true
  | (XMLRef | Name), _ => false
  | _, _ => true
  end.

(* Code points need at most seven decimal digits. *)
Fixpoint decimal (fuel : nat) (n : Z) : text :=
  match fuel with
  | O => []
  | S f => (if n <? 10 then [] else decimal f (n / 10)) ++ [48 + n mod 10]
  end.

Definition xml_escape n := [38;35] ++ decimal 7 n ++ [59].
Definition slash_escape n :=
  if n <? 256 then [92;120] ++ hex_digits 2 n else escape_point n.
Definition name_escape (lookup : Z -> option text) n :=
  match lookup n with
  | Some name => [92;78;123] ++ name ++ [125]
  | None => slash_escape n
  end.

Definition replacement kind lo hi :=
  match kind with
  | DecodeError => [65533]
  | EncodeError => repeat 63 (Z.to_nat (hi - lo))
  | TranslateError => repeat 65533 (Z.to_nat (hi - lo))
  end.

Lemma replacement_length kind lo hi :
  lo <= hi -> character_count (replacement kind lo hi) =
    match kind with DecodeError => 1 | _ => hi - lo end.
Proof.
  intros H. destruct kind; [reflexivity| |]; unfold character_count, replacement;
    rewrite repeat_length, Z2Nat.id; lia.
Qed.

Example xml_non_bmp : xml_escape 128013 = [38;35;49;50;56;48;49;51;59].
Proof. reflexivity. Qed.
Example slash_ascii : slash_escape 65 = [92;120;52;49].
Proof. reflexivity. Qed.
Example decode_once : replacement DecodeError 1 4 = [65533].
Proof. reflexivity. Qed.

(* Failure to read the input is a defined error. For successful reads the
   copying handlers require an ordered span and enough arithmetic range for
   the complete replacement. This excludes empty inputs with clipped start
   -1. The name buffer has at most 255 bytes plus four escape characters. *)
Definition span_ok op kind m int_max lo hi : Prop :=
  let width := hi - lo in
  match op with
  | Strict | Ignore => True
  | Replace => kind = DecodeError \/ 0 <= width <= m
  | XMLRef => 0 <= lo <= hi /\ 10 * width <= m
  | Name => 0 <= lo <= hi /\ 259 * width <= m
  | Backslash => 0 <= lo <= hi /\
      match kind with
      | DecodeError => 4 * width <= m
      | _ => 10 * width <= int_max /\ 10 * width <= m
      end
  end.

Record handler_model (W O E : Type) (m : Z) := {
  unicode : unicode_error_model W O E m;
  raising : error_model W O E;
  shared_exceptions : exceptions raising = view (fields unicode);
  classify : W -> O -> option (error_kind * E);
  classified : forall kind w x e, classify w x = Some (kind, e) <->
                                  error_instance unicode kind w x e;
  reject_handler : handler -> O -> W -> E -> W -> Prop;
  (* Fetching the Unicode name database can import a module. *)
  load_names : W -> api_result (Z -> option text) E -> W -> Prop;
  (* Includes allocating the replacement, index and tuple, and releasing
     temporaries, including a retained input object for copying handlers. *)
  make_pair : handler -> O -> text -> Z -> W -> api_result O E -> W -> Prop
}.
Arguments unicode {W O E m} _.
Arguments raising {W O E m} _.
Arguments shared_exceptions {W O E m} _.
Arguments classify {W O E m} _.
Arguments classified {W O E m} _.
Arguments reject_handler {W O E m} _.
Arguments load_names {W O E m} _.
Arguments make_pair {W O E m} _.

Section Handlers.
  Context {W O E : Type} {m : Z}.
  Variable model : handler_model W O E m.
  Let um := unicode model.
  Let exns := view (fields um).

  Definition endpoint_value side w e data :=
    clip side (character_count data) (ssize_value (position um side w e)).

  Definition admissible op int_max x w : Prop :=
    forall kind e input data,
      classify model w x = Some (kind, e) ->
      supports_error op kind = true ->
      read_member um kind Input w e = Returned (input, data) ->
      span_ok op kind m int_max (endpoint_value Start w e data) (endpoint_value End w e data).

  Definition answer_view after result data resume :=
    exists str index, group_items exns after result = Some [str;index] /\
      string_view (strings (codecs um)) after str data /\ integer_value um after index = Some resume.

  Definition answer op input data resume w out after :=
    make_pair model op input data resume w out after /\
    match out with
    | Returned result => answer_view after result data resume
    | Raised _ => True
    end.

  Definition rejected op x w (out : api_result O E) after :=
    exists e, out = Raised e /\ reject_handler model op x w e after.

  (* Strict delegates to PyErr_SetObject with the original instance and
     class. Exception normalization can fail or re-enter the runtime. *)
  Definition strict_call x w (out : api_result O E) after :=
    match instance_of exns w x with
    | None => rejected Strict x w out after
    | Some exc => exists e, out = Raised e /\
        set_object (raising model) (class_of exns w exc) (Some x) w e after
    end.

  Definition respond op kind x input data lo hi w out after :=
    let part := segment data lo hi in
    match op with
    | Strict => strict_call x w out after
    | Ignore => answer op input [] hi w out after
    | Replace => answer op input (replacement kind lo hi) hi w out after
    | XMLRef => answer op input (flat_map xml_escape part) hi w out after
    | Backslash => answer op input (flat_map slash_escape part) hi w out after
    | Name =>
        exists names mid, load_names model w names mid /\
        match names with
        | Raised e => out = Raised e /\ after = mid
        | Returned lookup => answer op input (flat_map (name_escape lookup) part) hi mid out after
        end
    end.

  Definition recover op x w out after :=
    match classify model w x with
    | None => rejected op x w out after
    | Some (kind, e) =>
        if supports_error op kind then
          match read_member um kind Input w e with
          | Raised why => exists err, out = Raised err /\ attr_failure um Input why w err after
          | Returned (input, data) =>
              respond op kind x input data (endpoint_value Start w e data)
                (endpoint_value End w e data) w out after
          end
        else rejected op x w out after
    end.

  Definition handle op :=
    match op with Strict => strict_call | _ => recover op end.

  Lemma strict_raises x w out after : handle Strict x w out after -> exists err, out = Raised err.
  Proof.
    unfold handle, strict_call, rejected. destruct (instance_of exns w x);
      intros [err [H _]]; eauto.
  Qed.

  Lemma replace_decode_ok int_max x w e :
    error_instance um DecodeError w x e -> admissible Replace int_max x w.
  Proof.
    intros Hkind kind err input data H _ _.
    rewrite (proj2 (classified model _ _ _ _) Hkind) in H. inversion H. left. reflexivity.
  Qed.

  Lemma replace_decode x w e input data result after :
    error_instance um DecodeError w x e ->
    read_member um DecodeError Input w e = Returned (input, data) ->
    handle Replace x w (Returned result) after ->
    answer_view after result [65533] (endpoint_value End w e data).
  Proof.
    intros Hkind Hinput. cbn [handle]. unfold recover.
    rewrite (proj2 (classified model _ _ _ _) Hkind).
    cbn [supports_error]. rewrite Hinput. intros [_ H]. exact H.
  Qed.

  Lemma ignore_success kind x w e input data result after :
    error_instance um kind w x e ->
    read_member um kind Input w e = Returned (input, data) ->
    handle Ignore x w (Returned result) after ->
    answer_view after result [] (endpoint_value End w e data).
  Proof.
    intros Hkind Hinput. cbn [handle]. unfold recover. rewrite (proj2 (classified model kind w x e) Hkind).
    cbn [supports_error]. rewrite Hinput. intros [_ H]. exact H.
  Qed.

  Lemma ignore_after_set x w e n mid input data result after :
    set_position um DecodeError End x e n w mid ->
    read_member um DecodeError Input w e = Returned (input, data) ->
    handle Ignore x mid (Returned result) after ->
    answer_view after result [] (clip End (character_count data) (ssize_value n)).
  Proof.
    intros [_ [Hinstance [Hpos [_ [_ [_ Hmembers]]]]]] Hinput Hcall.
    rewrite <- (Hmembers Input) in Hinput.
    pose proof (ignore_success _ _ _ _ _ _ _ _ Hinstance Hinput Hcall) as H.
    unfold endpoint_value in H. rewrite Hpos in H. exact H.
  Qed.
End Handlers.
