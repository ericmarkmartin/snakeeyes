From iris.base_logic.lib Require Import invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import MethodDef DescriptorDefs Descriptors.
From SnakeEyes.Iris Require Import Descriptors.
From SnakeEyes.CAPI Require Import Binary Reference ObjectCall DescriptorDefs.

Section Binding.
  Context `{!refinedcG Σ} {W O Fn C E : Type}.
  Variable m : descriptor_model W O Fn C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable context : C -> loc.
  Variable code : method_def Fn -> iProp Σ.
  Variable callbacks : getset_def Fn C -> iProp Σ.

  Local Definition entry (api : loc) := (object_binding (E:=E) owned (λ p : loc * loc, call_pair api p.1 p.2)).
  Local Notation arg := (λ h x, live_argument receiver h (Some x)).

  Definition create_api kind api :=
    create_spec m runtime arg (definition_at N address context code callbacks) kind (entry api).

  Definition wrapper_api api := wrapper_spec m runtime arg (entry api).
End Binding.
