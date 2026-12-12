From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result.
Local Open Scope Z_scope.

Inductive lookup_kind := Attribute | Item.
Inductive error_policy := Propagate | ReportUnraisable.

(* The binding classifies AttributeError for attributes and KeyError for
   items, including subclasses. Optimized lookups can detect a miss without
   constructing an exception. *)
Record lookup_model (World Object Exception : Type) := {
  get : lookup_kind -> Object -> Object -> World -> api_result Object Exception -> World -> Prop;
  direct_miss : lookup_kind -> Object -> Object -> World -> World -> Prop;
  is_missing : lookup_kind -> Exception -> bool;
  clear_missing : Exception -> World -> World -> Prop;
  discard_value : Object -> World -> World -> Prop;
  report : Exception -> World -> World -> Prop
}.

Arguments get {World Object Exception} _.
Arguments direct_miss {World Object Exception} _.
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

  Inductive optional_lookup : api_result (option Object) Exception -> World -> Prop :=
  | Found value after : get model kind obj key w (Returned value) after ->
      optional_lookup (Returned (Some value)) after
  | MissingDirect after : direct_miss model kind obj key w after ->
      optional_lookup (Returned None) after
  | MissingError e pending after : get model kind obj key w (Raised e) pending ->
      is_missing model kind e = true -> clear_missing model e pending after ->
      optional_lookup (Returned None) after
  | LookupError e after : get model kind obj key w (Raised e) after ->
      is_missing model kind e = false -> optional_lookup (Raised e) after.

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

Definition optional_status {O E} (out : api_result (option O) E) : Z :=
  match out with Returned (Some _) => 1 | Returned None => 0 | Raised _ => -1 end.
