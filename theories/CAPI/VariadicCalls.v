From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text VectorCall VariadicCalls.
From SnakeEyes.Iris Require Import VariadicCalls.
From SnakeEyes.CAPI Require Import CString ObjectCall BuildValue.

Definition with_sentinel (api : loc) (args : list loc) :=
  Call (Val api) (((λ h : loc, Val h) <$> args) ++ [Val NULL_loc]).
Definition without_sentinel (client : loc) (args : list loc) :=
  Call (Val client) ((λ h : loc, Val h) <$> args).

Definition call_function (api : loc) (arg : loc * unit * (loc * Qp) * list loc) :=
  Call (Val api) (Val arg.1.1.1 :: Val arg.1.2.1 :: ((λ h : loc, Val h) <$> arg.2)).
Definition call_method (api : loc) (arg : loc * (loc * Qp) * (loc * Qp) * list loc) :=
  Call (Val api) (Val arg.1.1.1 :: Val arg.1.1.2.1 :: Val arg.1.2.1 ::
                  ((λ h : loc, Val h) <$> arg.2)).

Section Calls.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : variadic_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Definition objects_api kind arity api :=
    objects_spec m runtime (live receiver) kind arity
      (object_binding owned (with_sentinel api)).

  Definition objects_client kind arity client :=
    objects_spec m runtime (live receiver) kind arity
      (object_binding owned (without_sentinel client)).

  Definition unnamed (_ : unit) (key : option text) : iProp Σ := ⌜key = None⌝%I.
  Definition named_input (s : loc * Qp) (key : option text) : iProp Σ :=
    (∃ name, ⌜key = Some name⌝ ∗ cstring_fraction s.1 s.2 name)%I.

  Definition function_api arity api :=
    format_spec m runtime (live receiver) (live owned) unnamed format arity
      (object_binding owned (call_function api)).
  Definition method_api arity api :=
    format_spec m runtime (live receiver) (live owned) named_input format arity
      (object_binding owned (call_method api)).
End Calls.
