From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Result Length.
Local Open Scope Z_scope.

(* Effective dispatch on the live receiver. The runtime supplies the
   selected slots, including fast paths for built-in singleton objects. *)
Inductive truth_route (Slot : Type) :=
| BoolSlot (s : Slot)
| LengthSlot (s : Slot)
| DefaultTrue.

Arguments BoolSlot {Slot} _.
Arguments LengthSlot {Slot} _.
Arguments DefaultTrue {Slot}.

(* Build a route from effective truth and length slots. For a C extension
   the effective truth-length slot can differ from the slot used by Size. *)
Definition select_truth {S} (slots : option S * option S) : truth_route S :=
  match slots with
  | (Some s, _) => BoolSlot s
  | (None, Some s) => LengthSlot s
  | (None, None) => DefaultTrue
  end.

Inductive truth_operation := IsTrue | LogicalNot.

Definition truth_int (op : truth_operation) (b : bool) : Z :=
  if (match op with IsTrue => b | LogicalNot => negb b end) then 1 else 0.

Definition length_truth {m E} (out : api_result (length_value m) E) : api_result bool E :=
  match out with
  | Returned n => Returned (negb (Z.eqb (length_Z n) 0))
  | Raised e => Raised e
  end.

Section Truth.
  Context {World Object Slot Exception : Type} {ssize_max : Z}.
  Variable slots : World -> Object -> option Slot * option Slot.
  (* These describe completing invocations, including any protocol conversion. *)
  Variable invoke_bool : Slot -> Object -> World -> api_result bool Exception -> World -> Prop.
  Variable invoke_len : Slot -> Object -> World ->
    api_result (length_value ssize_max) Exception -> World -> Prop.

  Inductive truth_call (o : Object) (w : World) : api_result bool Exception -> World -> Prop :=
  | TruthBool s out after : select_truth (slots w o) = BoolSlot s -> invoke_bool s o w out after ->
      truth_call o w out after
  | TruthLength s out after : select_truth (slots w o) = LengthSlot s -> invoke_len s o w out after ->
      truth_call o w (length_truth out) after
  | TruthDefault : select_truth (slots w o) = DefaultTrue -> truth_call o w (Returned true) w.

  Lemma truth_default_result o w out after :
    select_truth (slots w o) = DefaultTrue -> truth_call o w out after -> out = Returned true /\ after = w.
  Proof. intros Hroute Hcall. destruct Hcall; congruence || auto. Qed.
End Truth.
