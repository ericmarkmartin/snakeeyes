From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result StringBuffers Alias Introspection.
From SnakeEyes.Iris Require Import Contract Introspection.
From SnakeEyes.CAPI Require Import Unary Binary Reference Binding ObjectCall StringBuffers.

Section Directory.
  Context `{!refinedcG Σ} {W Slot E : Type} `{Countable Id}.
  Variable m : dir_model W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.

  Definition directory_api (api : loc) :=
    dir_spec m runtime (live_argument receiver) (object_binding owned (call_ptr api)).
End Directory.

Section Introspection.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable aliases : alias_model W O E.
  Variable strings : buffer_model W O loc E.
  Variable inspect : W -> O -> function_info O loc.

  Definition alias_entry (api : loc) :=
    object_binding (E:=E) owned (λ a : loc * loc, call_pair api a.1 a.2).
  Definition alias_api api := alias_spec aliases runtime receiver (alias_entry api).
  Definition name_api (api : loc) := func_name_spec runtime receiver read_loan missing strings inspect
    (projected_binding (call_ptr api) id).
  Definition desc_api (api : loc) := func_desc_spec runtime receiver read_loan inspect
    (projected_binding (call_ptr api) id).
End Introspection.
