From Stdlib Require Import String.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame SortCheck
  SortExamples ServiceUse ServiceFrame SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.

Definition from_locals (op : Expr.expression string) :=
  Body 9 ["obj";"name"] target_table (Expr.Return op).
Definition read_named_field := from_locals
  (Expr.GetAttr (Expr.Local "obj") (Expr.Local "name")).
Definition read_literal_field := from_locals
  (Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0)).

(* Equal identity implies the same service request. Aliasing the
   receiver and name is also reflected in the request. No check of
   the object's Unicode payload is implied by this result. *)
Example local_and_literal x :
  snd <$> service_plan read_named_field [x;12] =
    snd <$> service_plan read_literal_field [x;12].
Proof. reflexivity. Qed.

Example alias_request x :
  snd <$> service_plan read_named_field [x;x] = Some [AttributeRead x x].
Proof. reflexivity. Qed.

Example local_sensitive :
  let allow := λ need, bool_decide (need = AttributeRead 2 12) in
  installed_body allow read_named_field [2;12] = true ∧
  installed_body allow read_named_field [2;13] = false ∧
  installed_body allow read_literal_field [2;13] = true.
Proof. by repeat split. Qed.

(* A dynamic string supplied by a callback is an object but the
   check cannot predict which field will actually be requested. *)
Definition derived_name := from_locals
  (Expr.GetAttr (Expr.Local "obj") (Expr.Call (Expr.Local "name") [])).

Example needs_dynamic_name x f :
  analyze_frame derived_name 2 = Some [ReadLocal 0;ReadLocal 1;InvokeObject 0;LookupAttribute] ∧
  service_plan derived_name [x;f] = None.
Proof. by split. Qed.

(* The analysis keeps scalar constants distinct from identities.
   A successful boxed measurement needs the richer reached-operand
   proof in CacheSites because the length is chosen by the runtime. *)
Example known_or_dynamic_box x f :
  snd <$> service_plan (from_locals (Expr.BoxInteger (Expr.Scalar 7))) [x;f] =
    Some [IntegerBuild 7] ∧
  analyze_frame (use_body use_boxed) 2 = Some use_code ∧
  service_plan (use_body use_boxed) [f;x] = None.
Proof. by repeat split. Qed.
