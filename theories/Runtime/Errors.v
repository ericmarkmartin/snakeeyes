From Stdlib Require Import List Bool ZArith.
From SnakeEyes.Runtime Require Import Result Text Codecs.
Import ListNotations.

(* E indexes normalized exceptions. The same instance is an ordinary Python
   object when passed as an argument or held by a caller. *)
Record exception_view (W O E : Type) := {
  instance : E -> O;
  instance_of : W -> O -> option E;
  class_of : W -> E -> O;
  class_valid : W -> O -> Prop;
  instance_sound : forall w x e, instance_of w x = Some e ->
    instance e = x /\ class_valid w (class_of w e);
  subclass : W -> O -> O -> bool;
  subclass_refl : forall w cls, class_valid w cls -> subclass w cls cls = true;
  group_items : W -> O -> option (list O);
  traceback : W -> E -> option O;
  handled : W -> option E;
  none_object : O
}.
Arguments instance {W O E} _.
Arguments instance_of {W O E} _.
Arguments class_of {W O E} _.
Arguments class_valid {W O E} _.
Arguments instance_sound {W O E} _.
Arguments subclass {W O E} _.
Arguments subclass_refl {W O E} _.
Arguments group_items {W O E} _.
Arguments traceback {W O E} _.
Arguments handled {W O E} _.
Arguments none_object {W O E} _.

Section Matching.
  Context {W O E : Type}.
  Variable view : exception_view W O E.
  Variable w : W.

  (* Evidence of a finite, well-formed catch target. Flattening includes
     nested and empty tuples and reads tuple storage without iteration. *)
  Inductive targets : O -> list O -> Prop :=
  | TargetClass cls : class_valid view w cls -> targets cls [cls]
  | TargetGroup obj children groups : group_items view w obj = Some children ->
      Forall2 targets children groups -> targets obj (concat groups).

  Inductive given_class : O -> O -> Prop :=
  | GivenClass cls : class_valid view w cls -> given_class cls cls
  | GivenInstance obj e : instance_of view w obj = Some e -> given_class obj (class_of view w e).

  Definition accepts cls classes := existsb (subclass view w cls) classes.

  Lemma accepts_member cls classes :
    class_valid view w cls -> In cls classes -> accepts cls classes = true.
  Proof.
    intros Hclass Hin. apply existsb_exists. exists cls. split; [assumption|].
    apply subclass_refl. assumption.
  Qed.
End Matching.

Inductive builtin_error := BadArgument | NoMemory | BadInternalCall.

Record error_model (W O E : Type) := {
  exceptions : exception_view W O E;
  (* PyObject_IsSubclass here can invoke a metaclass hook. Exception
     matching above uses the type hierarchy directly. *)
  check_instance : E -> O -> W -> api_result bool E -> W -> Prop;
  construct_exception : O -> list O -> W -> api_result E E -> W -> Prop;
  chain_exception : option E -> E -> W -> W -> Prop;
  message_codec : codec_model W O E;
  release_message : O -> E -> W -> W -> Prop;
  builtin_class : builtin_error -> O;
  raise_builtin : builtin_error -> W -> api_result E E -> W -> Prop
}.
Arguments exceptions {W O E} _.
Arguments check_instance {W O E} _.
Arguments construct_exception {W O E} _.
Arguments chain_exception {W O E} _.
Arguments message_codec {W O E} _.
Arguments release_message {W O E} _.
Arguments builtin_class {W O E} _.
Arguments raise_builtin {W O E} _.

Section Raising.
  Context {W O E : Type}.
  Variable model : error_model W O E.
  Let view := exceptions model.

  Inductive arguments_for (w : W) : option O -> list O -> Prop :=
  | NoValue : arguments_for w None []
  | NoneValue : arguments_for w (Some (none_object view)) []
  | TupleValue x args : group_items view w x = Some args -> arguments_for w (Some x) args
  | SingleValue x : x <> none_object view -> group_items view w x = None ->
      arguments_for w (Some x) [x].

  (* A successful normalization supplies an instance to be chained. On
     failure the new error takes over the indicator instead. *)
  Inductive normalize (cls : O) (value : option O) (w : W) : api_result E E -> W -> Prop :=
  | Instantiate args out after :
      (forall x, value = Some x -> instance_of view w x = None) ->
      arguments_for w value args -> construct_exception model cls args w out after ->
      normalize cls value w out after
  | ReuseInstance x e after : value = Some x -> instance_of view w x = Some e ->
      check_instance model e cls w (Returned true) after ->
      normalize cls value w (Returned e) after
  | WrapInstance x e mid out after : value = Some x -> instance_of view w x = Some e ->
      check_instance model e cls w (Returned false) mid ->
      construct_exception model cls [x] mid out after -> normalize cls value w out after
  | CheckFailed x e err after : value = Some x -> instance_of view w x = Some e ->
      check_instance model e cls w (Raised err) after -> normalize cls value w (Raised err) after.

  Inductive set_object (cls : O) (value : option O) (w : W) : E -> W -> Prop :=
  | SetNormalized e mid after : normalize cls value w (Returned e) mid ->
      chain_exception model (handled view mid) e mid after -> set_object cls value w e after
  | SetFailure e after : normalize cls value w (Raised e) after -> set_object cls value w e after.

  Inductive set_string (cls : O) (bytes : text) (w : W) : E -> W -> Prop :=
  | InvalidMessage e after :
      decode_call (message_codec model) UTF8 None bytes w (Raised e) after ->
      set_string cls bytes w e after
  | Message obj decoded e mid after :
      decode_call (message_codec model) UTF8 None bytes w (Returned obj) decoded ->
      set_object cls (Some obj) decoded e mid ->
      release_message model obj e mid after -> set_string cls bytes w e after.

  Definition set_builtin kind w e after :=
    (raise_builtin model kind w (Returned e) after /\
      class_of view after e = builtin_class model kind) \/
    raise_builtin model kind w (Raised e) after.

  Lemma set_none_result cls w e after :
    set_object cls None w e after ->
    (exists mid, construct_exception model cls [] w (Returned e) mid /\
       chain_exception model (handled view mid) e mid after) \/
    construct_exception model cls [] w (Raised e) after.
  Proof.
    intros H. inversion H as [err mid ? Hnorm Hchain|err ? Hnorm]; subst;
      inversion Hnorm; subst; try discriminate;
      match goal with Ha : arguments_for _ None _ |- _ => inversion Ha; subst; eauto end.
  Qed.
End Raising.
