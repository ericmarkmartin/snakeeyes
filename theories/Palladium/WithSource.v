From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame.

(* The suite is a Return statement in the enclosing function. Both
   expressions use the same code identity, name table and constants.
   The target may shadow a formal. It is bound only after entry. *)
Record with_return (Name Id : Type) := WithReturn {
  manager_operand : Expr.expression Name;
  as_name : Name;
  suite : expression_body Name Id
}.
Arguments WithReturn {Name Id} _ _ _.
Arguments manager_operand {Name Id} _.
Arguments as_name {Name Id} _.
Arguments suite {Name Id} _.

Section Semantics.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.

  (* Select an object-valued answer or escaping exception. A scalar
     result requires explicit boxing to cross this interface. *)
  Definition object_expression locals (statement : Expr.statement Name) : effect W Id Id :=
    λ w out after, evaluate_return api table locals Possible statement w
      (λ r u, r = tagged_exit ObjectValue out ∧ (u,pending r) = (after,pending out)).
End Semantics.

Section With.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Local Notation body := (suite source).
  Local Notation table := (body_pool body).
  Local Notation incoming := (body_locals body xs).
  Definition with_locals value := (as_name source,ObjectValue value) :: incoming.
  Definition acquire_expression :=
    object_expression api table incoming (Expr.Return (manager_operand source)).
  Definition suite_expression value :=
    object_expression api table (with_locals value) (body_statement body).

  Context {Slot : Type} `{!EqDecision Id, !Countable Id}.
  Variable model : context_model W Id Slot Id.

  (* An acquisition error precedes all special method lookup. The
     post-acquisition world is the one in which __exit__ is captured. *)
  Definition evaluate_with : effect W (completion Id) Id :=
    chain acquire_expression (with_context model suite_expression).
End With.
