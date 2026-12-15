From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects Calls TypeCall CallFrame MethodConstructor.

(* Vectorcall versus a tp_call entry is an ABI choice. What that entry
   does is a second decision. For example, calling a class may use an
   overriding metaclass __call__ instead of type's built-in slot. *)
Inductive application_kind := ExistingCall | TypeApplication | MethodApplication.

Record application_plan (W O A E : Type) := ApplicationPlan {
  select_call : call_route -> W -> O -> application_kind;
  construct_call : O -> A -> effect W O E;
  method_call : O -> A -> effect W O E
}.
Arguments select_call {W O A E} _.
Arguments construct_call {W O A E} _.
Arguments method_call {W O A E} _.

Definition method_applications `{Countable Id} {W A N I Slot E}
    (select : call_route -> W -> Id -> application_kind)
    (types : constructor_model W Id A N I E)
    (methods : constructor_methods W Id A Slot E) : application_plan W Id A E :=
  {| select_call := select; construct_call := type_call types; method_call := python_call methods |}.

Section Choice.
  Context {W O A E : Type}.
  Variable base : call_model W O E.
  Variable plan : application_plan W O A E.

  Definition call_choice f (_ : A) w :=
    match dispatch base w f with
    | NotCallable => ExistingCall
    | route => select_call plan route w f
    end.

  Definition call_step (existing : O -> A -> effect W O E) kind :=
    match kind with
    | ExistingCall => existing
    | TypeApplication => construct_call plan
    | MethodApplication => method_call plan
    end.

  Definition evaluate_call existing f a : effect W O E := λ w,
    call_step existing (call_choice f a w) f a w.

  Lemma retains_not_callable existing f a w :
    dispatch base w f = NotCallable -> evaluate_call existing f a w = existing f a w.
  Proof. intros H. by rewrite /evaluate_call /call_choice H. Qed.

  Lemma chooses_type existing route f a w :
    dispatch base w f = route -> route ≠ NotCallable -> select_call plan route w f = TypeApplication ->
    evaluate_call existing f a w = construct_call plan f a w.
  Proof. intros Hr Hne Hkind. rewrite /evaluate_call /call_choice Hr. by destruct route; try rewrite Hkind. Qed.

  Lemma chooses_method existing route f a w :
    dispatch base w f = route -> route ≠ NotCallable -> select_call plan route w f = MethodApplication ->
    evaluate_call existing f a w = method_call plan f a w.
  Proof. intros Hr Hne Hkind. rewrite /evaluate_call /call_choice Hr. by destruct route; try rewrite Hkind. Qed.
End Choice.

Definition packed_call {W O E} (base : call_model W O E) f (a : packed_args O) :=
  apply_call base f a.1 a.2.

Definition packed_valid {W O E} (base : call_model W O E) w (a : packed_args O) :=
  optional_input (tuple_args base w) a.1 ∧ optional_input (dict_args base w) a.2.

Section Packed.
  Context {W O E : Type}.
  Variable base : call_model W O E.
  Variable plan : application_plan W O (packed_args O) E.

  Definition installed_calls : call_model W O E := {|
    tuple_args := tuple_args base;
    dict_args := dict_args base;
    dispatch := dispatch base;
    invoke := λ route f args kw w,
      match route with
      | NotCallable => invoke base NotCallable f args kw w
      | _ => call_step plan (λ x a, invoke base route x a.1 a.2)
          (select_call plan route w f) f (args,kw) w
      end;
    actual_type := actual_type base;
    is_type := is_type base;
    flags := flags base;
    subtype := subtype base;
    test_type := test_type base;
    type_field_value := type_field_value base;
    is_text := is_text base
  |}.

  Lemma installed_exact f a w out after :
    packed_call installed_calls f a w out after <->
    evaluate_call base plan (packed_call base) f a w out after.
  Proof.
    destruct a as [args kw]. rewrite /evaluate_call /call_choice /packed_call /apply_call /installed_calls /=.
    destruct (dispatch base w f) as [| |] eqn:Hroute; last first.
    { by rewrite /= Hroute. }
    all: match type of Hroute with _ = ?r => destruct (select_call plan r w f), out end;
      rewrite /= ?Hroute; intuition discriminate.
  Qed.
End Packed.
