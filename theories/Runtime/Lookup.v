From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Dictionary.
Local Open Scope Z_scope.

Inductive lookup_kind := Attribute | Item.
Inductive error_policy := Propagate | ReportUnraisable.

(* Generic attribute and item slots classify AttributeError and KeyError,
   including subclasses. A direct storage operation can instead distinguish
   absence from an exception raised by a key callback. *)
Record lookup_model (World Object Exception : Type) := {
  get : lookup_kind -> Object -> Object -> World -> api_result Object Exception -> World -> Prop;
  direct_lookup : lookup_kind -> World -> Object ->
                  option (Object -> api_result (option Object) Exception -> World -> Prop);
  is_missing : lookup_kind -> Exception -> bool;
  clear_missing : Exception -> World -> World -> Prop;
  discard_value : Object -> World -> World -> Prop;
  report : Exception -> World -> World -> Prop
}.

Arguments get {World Object Exception} _.
Arguments direct_lookup {World Object Exception} _.
Arguments is_missing {World Object Exception} _.
Arguments clear_missing {World Object Exception} _.
Arguments discard_value {World Object Exception} _.
Arguments report {World Object Exception} _.

Section Lookup.
  Context {World Object Exception : Type}.
  Variable model : lookup_model World Object Exception.
  Variable kind : lookup_kind.
  Variable obj key : Object.
  Variable w : World.

  Inductive via_slot : api_result (option Object) Exception -> World -> Prop :=
  | Found value after : get model kind obj key w (Returned value) after ->
      via_slot (Returned (Some value)) after
  | MissingError e pending after : get model kind obj key w (Raised e) pending ->
      is_missing model kind e = true -> clear_missing model e pending after ->
      via_slot (Returned None) after
  | LookupError e after : get model kind obj key w (Raised e) after ->
      is_missing model kind e = false -> via_slot (Raised e) after.

  (* A direct route can detect absence without manufacturing an exception.
     For exact dicts CPython 3.13 dispatches to PyDict_GetItemRef. *)
  Definition optional_lookup :=
    match direct_lookup model kind w obj with
    | Some probe => probe key
    | None => via_slot
    end.

  (* Both object-key and C-string presence functions consume a successful
     optional result before returning a Boolean. *)
  Inductive check_optional (lookup : api_result (option Object) Exception -> World -> Prop)
      (policy : error_policy) : api_result bool Exception -> World -> Prop :=
  | Present value mid after : lookup (Returned (Some value)) mid ->
      discard_value model value mid after -> check_optional lookup policy (Returned true) after
  | Absent after : lookup (Returned None) after -> check_optional lookup policy (Returned false) after
  | Propagated e after : policy = Propagate -> lookup (Raised e) after ->
      check_optional lookup policy (Raised e) after
  | Reported e mid after : policy = ReportUnraisable -> lookup (Raised e) mid ->
      report model e mid after -> check_optional lookup policy (Returned false) after.

  Definition presence := check_optional optional_lookup.

  Lemma checked_absence after :
    presence Propagate (Returned false) after -> optional_lookup (Returned None) after.
  Proof. intros H. inversion H; congruence. Qed.

  Lemma reported_success out after :
    presence ReportUnraisable out after -> exists b, out = Returned b.
  Proof. intros H. destruct H; eauto; discriminate. Qed.
End Lookup.

Section ExactDictionary.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable tables : dict_model W O E.

  Definition dictionary_route w x :=
    direct_lookup model Item w x = Some (fun k => lookup_value tables x k w).

  Lemma exact_item w x k :
    dictionary_route w x ->
    optional_lookup model Item x k w = lookup_value tables x k w.
  Proof. intros H. unfold optional_lookup. unfold dictionary_route in H. rewrite H. reflexivity. Qed.

  Lemma exact_item_error w x k e after :
    dictionary_route w x ->
    lookup_value tables x k w (Raised e) after ->
    optional_lookup model Item x k w (Raised e) after.
  Proof. intros Hroute. rewrite (exact_item _ _ _ Hroute). auto. Qed.
End ExactDictionary.

Definition optional_status {O E} (out : api_result (option O) E) : Z :=
  match out with Returned (Some _) => 1 | Returned None => 0 | Raised _ => -1 end.
