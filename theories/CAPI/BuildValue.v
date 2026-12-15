From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text BuildValue.
From SnakeEyes.Iris Require Import Contract BuildValue.
From SnakeEyes.CAPI Require Import Binary Reference Binding ObjectCall CString.
Require SnakeEyes.CAPI.VaList.

Definition unit_code (mode : ownership) : Z :=
  match mode with Retain => 79 | Transfer => 78 end.

Definition pattern (how : grouping) (modes : list ownership) : text :=
  let body := unit_code <$> modes in
  match how with Automatic => body | ExplicitTuple => 40 :: body ++ [41] end.

Section Build.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : build_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition format (p : loc * Qp) how modes :=
    cstring_fraction p.1 p.2 (pattern how modes).
  Definition live (r : loc -> O -> iProp Σ) h x := live_argument r h (Some x).

  Definition direct (arity : nat) (vs args : list loc) : iProp Σ :=
    ⌜vs = args /\ length vs = arity⌝%I.

  Definition build_call (api : loc) (arg : (loc * Qp) * list loc) :=
    Call (Val api) (Val arg.1.1 :: ((λ p : loc, Val p) <$> arg.2)).

  Definition build_api arity api :=
    build_spec m runtime (live receiver) (live owned) format (direct arity)
      (object_binding owned (build_call api)).
  Definition null_api api :=
    null_spec m runtime format (direct 1) NULL_loc
      (object_binding owned (build_call api)).

  Variable project : VaList.projection Σ.
  Definition cursor (v : loc) (args : list loc) :=
    VaList.active project v (VaList.Ptr VaList.Object <$> args).
  Definition vcall (api : loc) (arg : (loc * Qp) * loc) :=
    call_pair api arg.1.1 arg.2.
  Definition va_api api :=
    build_spec m runtime (live receiver) (live owned) format cursor
      (object_binding owned (vcall api)).
  Definition va_null_api api :=
    null_spec m runtime format cursor NULL_loc
      (object_binding owned (vcall api)).
End Build.
