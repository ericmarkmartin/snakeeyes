From Stdlib Require Import ZArith.
Local Open Scope Z_scope.

Inductive constant :=
| CNone | CFalse | CTrue | CEllipsis | CNotImplemented
| CZero | COne | CEmptyStr | CEmptyBytes | CEmptyTuple.

Definition constant_of_id (n : Z) :=
  match n with
  | 0 => Some CNone | 1 => Some CFalse | 2 => Some CTrue
  | 3 => Some CEllipsis | 4 => Some CNotImplemented
  | 5 => Some CZero | 6 => Some COne
  | 7 => Some CEmptyStr | 8 => Some CEmptyBytes | 9 => Some CEmptyTuple
  | _ => None
  end.

(* The model is for one initialized interpreter. Object identity distinguishes
   even constants which compare equal under Python rich comparison. *)
Record constant_model (W O E : Type) := {
  constant_object : constant -> O;
  distinct_constants : forall a b, constant_object a = constant_object b -> a = b;
  invalid_constant : Z -> W -> option E -> E -> W -> Prop
}.
Arguments constant_object {W O E} _.
Arguments distinct_constants {W O E} _.
Arguments invalid_constant {W O E} _.

Inductive singleton_test := IsNone | IsFalse | IsTrue.

Definition singleton_of op :=
  match op with IsNone => CNone | IsFalse => CFalse | IsTrue => CTrue end.

Definition identity {O} (x y : O) (n : Z) :=
  (x = y /\ n = 1) \/ (x <> y /\ n = 0).

Lemma constant_identity {W O E} (model : constant_model W O E) a b n :
  identity (constant_object model a) (constant_object model b) n ->
  identity a b n.
Proof.
  intros [[Heq Hn]|[Hne Hn]].
  - left. split; [apply (distinct_constants model) |]; assumption.
  - right. split; [intros ->; contradiction | assumption].
Qed.

Lemma true_constant {W O E} (model : constant_model W O E) c n :
  identity (constant_object model c) (constant_object model CTrue) n ->
  n = (match c with CTrue => 1 | _ => 0 end).
Proof.
  intros H. apply constant_identity in H.
  destruct H as [[-> Hn]|[Hne Hn]]; [exact Hn|].
  destruct c; congruence.
Qed.
