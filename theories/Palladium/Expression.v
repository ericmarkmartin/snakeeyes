From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Length CodeNames.
From SnakeEyes.Palladium Require Import Language Named.

(* A finite, untyped syntax. An integer in the constant pool denotes
   a Python object. Scalar is an internal machine integer instead.
   Attribute names are expressions, including ordinary dynamic locals. *)
Module Expr.
  Inductive expression (Name : Type) :=
    | Local (name : Name)
    | Constant (index : nat)
    | NameLiteral (index : nat)
    | Global (name_index : nat)
    | GetAttr (receiver name : expression Name)
    | Call (callee : expression Name) (arguments : list (expression Name))
    | Scalar (z : Z)
    | RawLength (object : expression Name)
    | BoxInteger (scalar : expression Name).
  Arguments Local {Name} _.
  Arguments Constant {Name} _.
  Arguments NameLiteral {Name} _.
  Arguments Global {Name} _.
  Arguments GetAttr {Name} _ _.
  Arguments Call {Name} _ _.
  Arguments Scalar {Name} _.
  Arguments RawLength {Name} _.
  Arguments BoxInteger {Name} _.

  Inductive statement (Name : Type) := Return (value : expression Name).
  Arguments Return {Name} _.

  Lemma expression_induction {Name} (P : expression Name -> Prop) :
    (∀ name, P (Local name)) ->
    (∀ n, P (Constant n)) ->
    (∀ n, P (NameLiteral n)) ->
    (∀ n, P (Global n)) ->
    (∀ x name, P x -> P name -> P (GetAttr x name)) ->
    (∀ f args, P f -> Forall P args -> P (Call f args)) ->
    (∀ z, P (Scalar z)) ->
    (∀ x, P x -> P (RawLength x)) ->
    (∀ x, P x -> P (BoxInteger x)) ->
    ∀ e, P e.
  Proof.
    intros Hl Hc Hn Hg Ha Hcall Hi Hlen Hbox.
    fix IH 1. intros [name|n|n|n|x k|f args|z|x|x].
    - apply Hl.
    - apply Hc.
    - apply Hn.
    - apply Hg.
    - apply Ha; apply IH.
    - apply Hcall; first apply IH.
      induction args as [|a args Hargs]; constructor; [apply IH|apply Hargs].
    - apply Hi.
    - apply Hlen, IH.
    - apply Hbox, IH.
  Qed.
End Expr.

Inductive datum (Id : Type) :=
  | ObjectValue (x : Id)
  | ScalarValue (z : Z).
Arguments ObjectValue {Id} _.
Arguments ScalarValue {Id} _.
Definition expression_result Id := api_result (datum Id) Id.

Record pools (Id : Type) := Pools {
  constants : list Id;
  name_literals : code_names Id
}.
Arguments Pools {Id} _ _.
Arguments constants {Id} _.
Arguments name_literals {Id} _.
Definition pool_roots {Id} (t : pools Id) := constants t ++ name_ids (name_literals t).

(* Resolution is a runtime effect, distinct from loading the literal.
   There is no special syntax for a global spelled len or getattr.
   An invocation sees the actual callee, then the argument identities
   in their original left-to-right order. *)
Record expression_runtime (W Id : Type) := ExpressionRuntime {
  resolve_global : Id -> effect W Id Id;
  lookup_field : Id -> Id -> effect W Id Id;
  call_object : Id -> list Id -> effect W Id Id;
  scalar_bound : Z;
  raw_length : Id -> effect W (length_value scalar_bound) Id;
  wrap_integer : Z -> effect W Id Id
}.
Arguments ExpressionRuntime {W Id} _ _ _ _ _ _.
Arguments resolve_global {W Id} _.
Arguments lookup_field {W Id} _.
Arguments call_object {W Id} _.
Arguments scalar_bound {W Id} _.
Arguments raw_length {W Id} _.
Arguments wrap_integer {W Id} _.

(* Connect ordinary scalar length calls without changing their bound,
   dispatch, callback, ownership or exception protocol. *)
Definition expression_layer {W Id Slot F} (m : runtime_model W Id Slot F)
    resolve attr call wrap :=
  ExpressionRuntime resolve attr call (maximum m) (size_action m) wrap.

Definition impossible_effect {W A E} : effect W A E := λ _ _ _, False.
Definition option_effect {W A E} (v : option A) : effect W A E :=
  match v with Some x => succeed x | None => impossible_effect end.
Definition lift_value {W Id A} (tag : A -> datum Id) (op : effect W A Id) :=
  chain op (λ v, succeed (tag v)).

Fixpoint as_objects {Id} (args : list (datum Id)) : option (list Id) :=
  match args with
  | [] => Some []
  | ObjectValue x :: rest => cons x <$> as_objects rest
  | ScalarValue _ :: _ => None
  end.

Section Primitives.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Local Notation action := (effect W (datum Id) Id).
  Implicit Types v k : datum Id.

  Definition global_effect v : action :=
    match v with
    | ObjectValue name => lift_value ObjectValue (resolve_global api name)
    | _ => impossible_effect
    end.

  Definition attribute_effect v k : action :=
    match v, k with
    | ObjectValue x, ObjectValue name => lift_value ObjectValue (lookup_field api x name)
    | _, _ => impossible_effect
    end.

  Definition call_effect v args : action :=
    match v, as_objects args with
    | ObjectValue f, Some xs => lift_value ObjectValue (call_object api f xs)
    | _, _ => impossible_effect
    end.

  Definition measure_effect v : action :=
    match v with
    | ObjectValue x => lift_value (λ n, ScalarValue (length_Z n)) (raw_length api x)
    | _ => impossible_effect
    end.

  Definition wrap_effect v : action :=
    match v with
    | ScalarValue z => lift_value ObjectValue (wrap_integer api z)
    | _ => impossible_effect
    end.
End Primitives.

Lemma lifted_object_returned {W Id} (op : effect W Id Id) w v after :
  lift_value ObjectValue op w (Returned v) after <->
    ∃ x, op w (Returned x) after ∧ v = ObjectValue x.
Proof.
  rewrite /lift_value chain_returned /succeed. split.
  - intros (x & mid & H & [= ->] & ->). by exists x.
  - intros (x & H & ->). by exists x, after.
Qed.

Lemma lifted_error {W Id A} (tag : A -> datum Id) (op : effect W A Id) w e after :
  lift_value tag op w (Raised e) after <-> op w (Raised e) after.
Proof.
  rewrite /lift_value chain_raised /succeed.
  split; [by intros [H|(x & mid & H & He & _) ]|by left].
Qed.
