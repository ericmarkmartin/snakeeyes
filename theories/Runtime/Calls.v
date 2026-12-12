From Stdlib Require Import List ZArith.
From SnakeEyes.Runtime Require Import Result Operators Text.
Import ListNotations.

Inductive call_route := VectorCall | CallSlot | NotCallable.
Inductive type_test := InstanceTest | SubclassTest.
Inductive type_field := TypeName | QualName | FullyQualified | ModuleName.

(* All three public call signatures share this runtime boundary. The
   binding may implement the callable in Python, C or another language. *)
Record call_model (W O E : Type) := {
  tuple_args : W -> O -> Prop;
  dict_args : W -> O -> Prop;
  dispatch : W -> O -> call_route;
  invoke : call_route -> O -> option O -> option O -> W -> api_result O E -> W -> Prop;
  actual_type : W -> O -> O;
  is_type : W -> O -> Prop;
  flags : W -> O -> Z;
  subtype : W -> O -> O -> bool;
  test_type : type_test -> O -> O -> W -> api_result bool E -> W -> Prop;
  type_field_value : type_field -> O -> W -> api_result O E -> W -> Prop;
  is_text : W -> O -> Prop
}.
Arguments tuple_args {W O E} _.
Arguments dict_args {W O E} _.
Arguments dispatch {W O E} _.
Arguments invoke {W O E} _.
Arguments actual_type {W O E} _.
Arguments is_type {W O E} _.
Arguments flags {W O E} _.
Arguments subtype {W O E} _.
Arguments test_type {W O E} _.
Arguments type_field_value {W O E} _.
Arguments is_text {W O E} _.

Definition optional_input {O} (valid : O -> Prop) (arg : option O) :=
  match arg with None => True | Some obj => valid obj end.

Section Calls.
  Context {W O E : Type}.
  Variable model : call_model W O E.

  Definition apply_call obj args kwargs w out after :=
    let route := dispatch model w obj in
    invoke model route obj args kwargs w out after /\
    match out with Returned _ => route <> NotCallable | Raised _ => True end.

  Lemma no_call_slot obj args kwargs w out after :
    dispatch model w obj = NotCallable -> apply_call obj args kwargs w out after ->
    exists e, out = Raised e.
  Proof. intros H [_ Hout]. destruct out; [contradiction|eauto]. Qed.

  (* A heap type's __module__ can hold an arbitrary Python object. *)
  Definition field_call field obj w out after :=
    type_field_value model field obj w out after /\
    match field, out with
    | ModuleName, _ | _, Raised _ => True
    | _, Returned value => is_text model after value
    end.
End Calls.

Inductive comparison := Less | LessEqual | Equal | Unequal | Greater | GreaterEqual.
Definition comparison_code op : Z :=
  match op with Less => 0 | LessEqual => 1 | Equal => 2 | Unequal => 3
              | Greater => 4 | GreaterEqual => 5 end.
Definition swapped op :=
  match op with Less => Greater | LessEqual => GreaterEqual | Greater => Less
              | GreaterEqual => LessEqual | _ => op end.

Lemma swap_twice op : swapped (swapped op) = op.
Proof. destruct op; reflexivity. Qed.

Definition compare_order op (n : Z) :=
  match op with
  | Less => Z.ltb n 0 | LessEqual => Z.leb n 0 | Equal => Z.eqb n 0
  | Unequal => negb (Z.eqb n 0) | Greater => Z.ltb 0 n | GreaterEqual => Z.leb 0 n
  end.

Record comparison_model (W O E : Type) := {
  identical : O -> O -> bool;
  truth_object : bool -> O;
  not_implemented : O;
  unicode_view : W -> O -> option text;
  enter_comparison : W -> api_result unit E -> W -> Prop;
  prefer_reverse : W -> O -> O -> bool;
  (* An absent slot or a consumed NotImplemented is Returned None. *)
  try_compare : comparison -> O -> O -> W -> api_result (option O) E -> W -> Prop;
  unsupported : comparison -> O -> O -> W -> E -> W -> Prop;
  truth_and_release : O -> W -> api_result bool E -> W -> Prop
}.
Arguments identical {W O E} _.
Arguments truth_object {W O E} _.
Arguments not_implemented {W O E} _.
Arguments unicode_view {W O E} _.
Arguments enter_comparison {W O E} _.
Arguments prefer_reverse {W O E} _.
Arguments try_compare {W O E} _.
Arguments unsupported {W O E} _.
Arguments truth_and_release {W O E} _.

Section Compare.
  Context {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable op : comparison.
  Variable x y : O.

  Definition unicode_comparison w :=
    match unicode_view model w x, unicode_view model w y with
    | Some s, Some t => truth_object model (compare_order op (compare_text s t))
    | _, _ => not_implemented model
    end.

  Definition identity_result :=
    match op with
    | Equal => Some (identical model x y)
    | Unequal => Some (negb (identical model x y))
    | _ => None
    end.

  Definition fallback w out after :=
    match identity_result with
    | Some b => out = Returned (truth_object model b) /\ after = w
    | None => exists e, out = Raised e /\ unsupported model op x y w e after
    end.

  Definition attempt (reverse : bool) :=
    if reverse then try_compare model (swapped op) y x else try_compare model op x y.

  Inductive compare_call (w : W) : api_result O E -> W -> Prop :=
  | RecursionError e after : enter_comparison model w (Raised e) after -> compare_call w (Raised e) after
  | CompareSlots mid out after : enter_comparison model w (Returned tt) mid ->
      phase attempt (if prefer_reverse model mid x y then [true;false] else [false;true])
        mid fallback out after -> compare_call w out after.

  Inductive interpreted (w : W) : api_result bool E -> W -> Prop :=
  | ComparisonError e after : compare_call w (Raised e) after -> interpreted w (Raised e) after
  | ComparisonTruth obj mid out after : compare_call w (Returned obj) mid ->
      truth_and_release model obj mid out after -> interpreted w out after.

  Definition compare_bool w out after :=
    match identical model x y, identity_result with
    | true, Some b => out = Returned b /\ after = w
    | _, _ => interpreted w out after
    end.
End Compare.

Lemma identical_equal {W O E} (model : comparison_model W O E) x y w out after :
  identical model x y = true -> compare_bool model Equal x y w out after ->
  out = Returned true /\ after = w.
Proof. intros H. unfold compare_bool, identity_result. rewrite H. auto. Qed.
