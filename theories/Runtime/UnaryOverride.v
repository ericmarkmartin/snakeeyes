From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes
  Integral Number Methods MethodNumber.

(* The positive descriptor (5) returns a bound callable (6). Releasing
   that callable installs a new __neg__ function (9) for the arithmetic
   result. The old function (10) and instance field (12) are decoys. *)
Inductive unary_mode := Alias | DifferentResult | NegativeRaises.
Inductive unary_error := ArithmeticError | Stale.
Inductive unary_event :=
| BindPositive
| Call (f : nat) (args : list nat)
| ReleaseTarget (f : nat) (err : option unary_error)
| ReleaseIntermediate (obj : nat) (err : option unary_error).

Record unary_world := UnaryWorld {
  mode : unary_mode;
  installed : bool;
  history : list unary_event
}.

Definition start m := UnaryWorld m false [].
Definition emit w e := UnaryWorld (mode w)
  (match e with ReleaseTarget 6 _ => true | _ => installed w end) (history w ++ [e]).
Definition intermediate m := match m with Alias => 4 | _ => 8 end.
Definition answer m : api_result nat unary_error :=
  match m with
  | Alias => Returned 4
  | DifferentResult => Returned 11
  | NegativeRaises => Raised ArithmeticError
  end.

Definition plain (cls : nat) kind := ObjectRecord cls kind ∅ [].
Definition negative_field w := if installed w then 9 else 10.
Definition class_with_negative w :=
  put_attribute (plain 0 (ClassBases [1])) (unary_name Negative) (negative_field w).
Definition instance cls := put_attribute (plain cls Ordinary) (unary_name Negative) 12.
Definition unary_graph w : object_heap nat :=
  <[4 := Some (instance 2)]> (<[8 := Some (instance 3)]>
  (<[2 := Some (put_attribute (class_with_negative w) (unary_name Positive) 5)]>
  (<[3 := Some (class_with_negative w)]>
  (<[1 := Some (plain 0 (ClassBases []))]>
  (<[0 := Some (plain 0 (ClassBases [1]))]>
    (gset_to_gmap (Some (plain 1 Ordinary)) ({[5;6;9;10;11;12]} : gset nat))))))).

Definition unary_attrs : attribute_model unary_world nat unit unary_error := {|
  graph := unary_graph;
  ancestors := λ _ cls, match cls with 1 => [] | _ => [1] end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d x w out after,
    out = match d,x with 5,4 => Returned 6 | _,_ => Raised Stale end /\
    after = emit w BindPositive;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition call_result m (f : nat) (args : list nat) : api_result nat unary_error :=
  match f,args with
  | 6,[] => Returned (intermediate m)
  | 9,[x] => if bool_decide (x = intermediate m) then answer m else Raised Stale
  | _,_ => Raised Stale
  end.

Definition methods : method_model unary_world nat unit unary_error := {|
  method_attrs := unary_attrs;
  direct_plan := λ _ d _, match d with 9 | 10 => Some FunctionDescriptor | _ => None end;
  call_function := λ f args w out after,
    out = call_result (mode w) f args /\ after = emit w (Call f args);
  drop_target := λ t err w after, after = emit w (ReleaseTarget (method_function t) err)
|}.

Definition release obj err w after := after = emit w (ReleaseIntermediate obj err).
Definition bound m := emit (start m) BindPositive.
Definition called m := emit (bound m) (Call 6 []).
Definition changed m := emit (called m) (ReleaseTarget 6 None).
Definition negated m := emit (changed m) (Call 9 [intermediate m]).
Definition finished m := emit (negated m) (ReleaseTarget 9 (pending (answer m))).
Definition final m := emit (finished m) (ReleaseIntermediate (intermediate m) (pending (answer m))).

Lemma changed_lookup m :
  find_special unary_attrs (unary_name Negative) (called m) (intermediate m) = Some 10 /\
  field_at (unary_graph (changed m)) (intermediate m) (unary_name Negative) = Some 12 /\
  find_special unary_attrs (unary_name Negative) (changed m) (intermediate m) = Some 9.
Proof. destruct m; by repeat split. Qed.

Section Unary.
  Variable numbers : integral_model unary_world nat unary_error.
  Definition finalizer : unary_profile unary_world nat unit unit unary_error := {|
    unary_methods := methods;
    integers := numbers;
    numeric_slot := λ _ _ _, Some PythonNumber;
    unsupported := λ _ _ _ _ _, False;
    absent_method := λ _ _ _ _ _, False;
    warn_invert := λ _ _ _, False;
    native_number := λ _ _ _ _ _ _, False
  |}.

  Lemma first_call m :
    effect_at (number_call finalizer Positive 4) (start m)
      (Returned (intermediate m)) (changed m).
  Proof.
    apply (callback_at finalizer Positive 4 _ 5 (Target 6 None) (bound m)
      _ (called m)); [done|done| |by intros|by intros].
    change (effect_at (chain (descriptor_value unary_attrs 5 4) (λ f, succeed (Target f None)))
      (start m) (Returned (Target 6 None)) (bound m)).
    apply (chain_success_at _ _ 6 _ (bound m)); by intros.
  Qed.

  Lemma second_call m :
    effect_at (number_call finalizer Negative (intermediate m)) (changed m)
      (answer m) (finished m).
  Proof.
    apply (callback_at finalizer Negative _ _ 9 (Target 9 (Some (intermediate m))) (changed m)
      _ (negated m)); [done|exact (proj2 (proj2 (changed_lookup m)))| | |by intros].
    - destruct m; by intros.
    - destruct m; by intros.
  Qed.

  Lemma unary_trace m :
    effect_at (negate_positive finalizer release 4) (start m) (answer m) (final m).
  Proof.
    apply (negate_positive_at _ _ _ _ (intermediate m) (changed m) _ (finished m)).
    - apply first_call.
    - apply second_call.
    - by intros.
  Qed.
End Unary.
