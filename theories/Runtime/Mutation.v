From Stdlib Require Import List ZArith Lia.
From Stdlib.Sorting Require Import Permutation.
From SnakeEyes.Runtime Require Import Result Indexed.
Import ListNotations.

(* DictWrite bypasses Python overrides. ItemWrite prefers mapping assignment
   to sequence assignment. The binding handles key conversion and callbacks. *)
Inductive write_kind := AttrWrite | ItemWrite | DictWrite.
Inductive write_route := AttributeSlot | MappingSlot | SequenceSlot | DictStorage | NoWrite.
Inductive write_slot := SetAttribute | AssignSubscript | AssignIndex.

Definition select_write kind (has : write_slot -> bool) :=
  match kind with
  | AttrWrite => if has SetAttribute then AttributeSlot else NoWrite
  | ItemWrite => if has AssignSubscript then MappingSlot
                 else if has AssignIndex then SequenceSlot else NoWrite
  | DictWrite => DictStorage
  end.

Record write_model (World Object Exception : Type) := {
  is_unicode : World -> Object -> Prop;
  is_dictionary : World -> Object -> Prop;
  write_slots : World -> Object -> write_slot -> bool;
  write_effect : write_route -> Object -> Object -> option Object ->
                 World -> api_result unit Exception -> World -> Prop
}.
Arguments is_unicode {World Object Exception} _.
Arguments is_dictionary {World Object Exception} _.
Arguments write_slots {World Object Exception} _.
Arguments write_effect {World Object Exception} _.

Definition write_allowed {W O E} (model : write_model W O E) kind w obj key :=
  match kind with
  | AttrWrite => is_unicode model w key
  | ItemWrite => True
  | DictWrite => is_dictionary model w obj
  end.

Definition write_call {W O E} (model : write_model W O E) kind obj key value w out after :=
  let route := select_write kind (write_slots model w obj) in
  write_effect model route obj key value w out after /\
  match out with Returned _ => route <> NoWrite | Raised _ => True end.

Inductive list_order := ReverseList | SortList.

Section Lists.
  Context {World Object Exception : Type}.
  Variable model : array_model World Object Exception.
  Variable sort_effect : Object -> World -> api_result unit Exception -> World -> Prop.

  (* A comparison can run arbitrary code. On failure, do not assume that
     sorting rolled back or that the original order was preserved. *)
  Inductive order_call (op : list_order) (obj : Object) (items : list Object) (w : World)
      : api_result unit Exception -> World -> Prop :=
  | Reversed after : op = ReverseList ->
      committed model obj w (rev items) after -> order_call op obj items w (Returned tt) after
  | Sorted result after : op = SortList -> sort_effect obj w (Returned tt) after ->
      Permutation items result -> contents model ListPayload after obj = Some result ->
      order_call op obj items w (Returned tt) after
  | SortError e after : op = SortList -> sort_effect obj w (Raised e) after ->
      order_call op obj items w (Raised e) after.

  Definition append_call obj items w value :=
    array_insert model obj items w (Z.of_nat (length items)) value.

  Lemma append_contents obj items w value after :
    append_call obj items w value (Returned tt) after ->
    contents model ListPayload after obj = Some (items ++ [value]).
  Proof.
    intros H. inversion H as [final [_ Hitems]|]; subst.
    unfold insert_at, insertion_offset in Hitems.
    assert (Hnonneg : (Z.of_nat (length items) <? 0)%Z = false) by (apply Z.ltb_ge; lia).
    rewrite Hnonneg in Hitems.
    rewrite Z.min_id, Nat2Z.id, firstn_all, skipn_all in Hitems. exact Hitems.
  Qed.
End Lists.

Inductive table_kind := Dictionary | SetTable.
Inductive key_action := ContainsKey (kind : table_kind) | DiscardKey.

(* Lookup includes hashing and equality, both of which may re-enter Python.
   On a hit the binding supplies the actual resident key, which may only be
   equal to the search key. Removal can release it and run finalizers. *)
Record table_model (World Object Exception : Type) := {
  table_family : table_kind -> World -> Object -> Prop;
  mutable_set : World -> Object -> Prop;
  find_key : table_kind -> Object -> Object -> World ->
             api_result (option Object) Exception -> World -> Prop;
  remove_key : Object -> Object -> World -> World -> Prop;
  add_key : Object -> Object -> World -> api_result unit Exception -> World -> Prop;
  empty_set : Object -> World -> World -> Prop;
  pop_key : Object -> World -> api_result Object Exception -> World -> Prop
}.
Arguments table_family {World Object Exception} _.
Arguments mutable_set {World Object Exception} _.
Arguments find_key {World Object Exception} _.
Arguments remove_key {World Object Exception} _.
Arguments add_key {World Object Exception} _.
Arguments empty_set {World Object Exception} _.
Arguments pop_key {World Object Exception} _.

Section Tables.
  Context {World Object Exception : Type}.
  Variable model : table_model World Object Exception.

  Definition table_allowed action w obj :=
    match action with
    | ContainsKey family => table_family model family w obj
    | DiscardKey => mutable_set model w obj
    end.

  Definition table_for action :=
    match action with ContainsKey family => family | DiscardKey => SetTable end.

  Inductive key_call (action : key_action) (obj key : Object) (w : World)
      : api_result bool Exception -> World -> Prop :=
  | KeyMissing after : find_key model (table_for action) obj key w (Returned None) after ->
      key_call action obj key w (Returned false) after
  | KeyHit stored mid after :
      find_key model (table_for action) obj key w (Returned (Some stored)) mid ->
      (match action with
       | DiscardKey => remove_key model obj stored mid after
       | ContainsKey _ => after = mid
       end) -> key_call action obj key w (Returned true) after
  | KeyError e after : find_key model (table_for action) obj key w (Raised e) after ->
      key_call action obj key w (Raised e) after.
End Tables.
