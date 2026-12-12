From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Lookup Dictionary Mutation.

Inductive name_target := AttrName | ItemName | DictName.
Inductive decoding := Decode | Intern | InternDictKey.

(* A successful decoder returns a temporary strong reference. The runtime
   chooses the canonical object for interned names. *)
Record name_model (W O E : Type) := {
  lookups : lookup_model W O E;
  dictionaries : dict_model W O E;
  writes : write_model W O E;
  decode : decoding -> list Z -> W -> api_result O E -> W -> Prop;
  utf8_payload : W -> O -> list Z -> Prop;
  release_name : O -> W -> W -> Prop;
  legacy_slot : bool -> W -> O -> bool;
  raw_get : O -> list Z -> W -> api_result O E -> W -> Prop;
  raw_write : O -> list Z -> option O -> W -> api_result unit E -> W -> Prop
}.
Arguments lookups {W O E} _.
Arguments dictionaries {W O E} _.
Arguments writes {W O E} _.
Arguments decode {W O E} _.
Arguments utf8_payload {W O E} _.
Arguments release_name {W O E} _.
Arguments legacy_slot {W O E} _.
Arguments raw_get {W O E} _.
Arguments raw_write {W O E} _.

Section Names.
  Context {W O E : Type}.
  Variable model : name_model W O E.

  Definition decode_name how bytes w out after :=
    decode model how bytes w out after /\
    match out with Returned name => utf8_payload model after name bytes | Raised _ => True end.

  Inductive with_name {A} (how : decoding) (bytes : list Z)
      (action : O -> W -> api_result A E -> W -> Prop) (w : W) : api_result A E -> W -> Prop :=
  | DecodeError e after : decode_name how bytes w (Raised e) after ->
      with_name how bytes action w (Raised e) after
  | Decoded name mid out done after :
      decode_name how bytes w (Returned name) mid -> action name mid out done ->
      release_name model name done after -> with_name how bytes action w out after.

  (* tp_getattr/tp_setattr are legacy char* slots. They get the raw name
     without first creating a Unicode key. *)
  Definition uses_raw kind w x :=
    match kind with Attribute => legacy_slot model false w x | Item => false end.

  Definition read_name kind x bytes w :=
    if uses_raw kind w x then raw_get model x bytes w
    else with_name Decode bytes (get (lookups model) kind x) w.

  Inductive raw_optional (x : O) (bytes : list Z) (w : W) : api_result (option O) E -> W -> Prop :=
  | RawHit item after : raw_get model x bytes w (Returned item) after ->
      raw_optional x bytes w (Returned (Some item)) after
  | RawMissing e mid after : raw_get model x bytes w (Raised e) mid ->
      is_missing (lookups model) Attribute e = true -> clear_missing (lookups model) e mid after ->
      raw_optional x bytes w (Returned None) after
  | RawFailure e after : raw_get model x bytes w (Raised e) after ->
      is_missing (lookups model) Attribute e = false -> raw_optional x bytes w (Raised e) after.

  Definition optional_name kind x bytes w :=
    if uses_raw kind w x then raw_optional x bytes w
    else with_name Decode bytes (optional_lookup (lookups model) kind x) w.

  Definition name_lookup target x bytes w :=
    match target with
    | AttrName => optional_name Attribute x bytes w
    | ItemName => optional_name Item x bytes w
    | DictName => with_name Decode bytes (lookup_value (dictionaries model) x) w
    end.

  Definition valid_target target w x :=
    match target with DictName => dictionary (dictionaries model) w x | _ => True end.

  Inductive dict_borrow (x : O) (bytes : list Z) (w : W) : option O -> W -> Prop :=
  | BadKey e mid after : decode_name Decode bytes w (Raised e) mid ->
      report (lookups model) e mid after -> dict_borrow x bytes w None after
  | Borrowed item after :
      with_name Decode bytes (dict_get (dictionaries model) Suppress x) w (Returned item) after ->
      dict_borrow x bytes w item after.

  Definition named_presence kind policy x bytes w :=
    check_optional (lookups model) (optional_name kind x bytes w) policy.

  Definition name_write target x bytes value w :=
    let kind := match target with AttrName => AttrWrite | ItemName => ItemWrite | DictName => DictWrite end in
    let how := match target, value with
               | AttrName, _ => Intern | DictName, Some _ => InternDictKey | _, _ => Decode end in
    if match target with AttrName => legacy_slot model true w x | _ => false end
    then raw_write model x bytes value w
    else with_name how bytes (fun name => write_call (writes model) kind x name value) w.
End Names.
