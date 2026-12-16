From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Construction Capsules ObservedFill.
From SnakeEyes.Iris Require Import Contract Construction Capsules ObjectCall.
Import ListNotations.
Local Open Scope Z_scope.

Section Observer.
  Context {Σ : gFunctors} {W O P E H V : Type}.
  Variable model : construction_model W O E.
  Variable caps : capsule_model W O P E.
  Variable ptr : O -> P.
  Variable cell callback : P.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable receiver : H -> option O -> iProp Σ.
  Variable loan incoming owns : H -> O -> iProp Σ.
  Variable building : array_kind -> H -> O -> list (option O) -> iProp Σ.
  Variable storage : capsule P -> iProp Σ.
  Variable writable : iProp Σ.
  Variable seen : O -> iProp Σ.
  Local Notation slot := (building TuplePayload).
  Local Notation put := (Construction.fill model TuplePayload).
  Local Notation empty := (empty_observer ptr).
  Local Notation linked := (linked_observer ptr cell).
  Local Notation armed := (armed_observer ptr cell callback).
  Local Notation action := (observed_fill model caps ptr cell callback).

  (* The capsule address came from the constructor. Its ownership
     permits the context edit. After the first stealing write, the
     second edit instead borrows through the private slot. *)
  Definition stored_loan p x h old : iProp Σ :=
    (∀ w after, ⌜Capsules.contents caps w old = Some (linked x)⌝ -∗
      ⌜put x [None] 0 old w [Some old] (Returned tt) after⌝ -∗
      slot p x [Some old] -∗
      ⌜Capsules.contents caps after old = Some (linked x)⌝ ∗ receiver h (Some old) ∗
      (receiver h (Some old) -∗ slot p x [Some old]))%I.

  Definition observer_access p x : iProp Σ :=
    (∀ v h old, ⌜denotes v (Some h)⌝ -∗ owns h old -∗ test h ∗ receiver h (Some old) ∗
      (receiver h (Some old) -∗ incoming h old ∗ stored_loan p x h old))%I.

  (* A runtime supporting synchronous release must let the caller
     recover the borrowed output after the second fill. This linear
     obligation is issued when arming the observer. The ordinary
     fill specification does not guarantee a destructor will run. *)
  Definition release_receipt x old y : iProp Σ :=
    (∀ w after, ⌜Capsules.contents caps w old = Some (armed x)⌝ -∗
      ⌜put x [Some old] 0 y w [Some y] (Returned tt) after⌝ -∗
      runtime after None -∗ ⌜observed_release model caps ptr cell callback x old y w after⌝ ∗
        runtime after None ∗ seen y)%I.

  Definition observer_resources p x y :=
    (observer_access p x ∗ storage (empty x) ∗
      (storage (empty x) ==∗ storage (linked x)) ∗
      (∀ old, writable -∗ storage (linked x) ==∗ storage (armed x) ∗ release_receipt x old y))%I.

  Definition observed_post p q x y w out : iProp Σ :=
    (∃ after, ⌜action x y w out after⌝ ∗ runtime after (pending_error out) ∗
      match out with
      | Returned tt => ⌜Indexed.contents (Construction.arrays model) TuplePayload after x = Some [y]⌝ ∗
          owns p x ∗ loan q y ∗ seen y
      | Raised _ => slot p x [None] ∗ loan q y ∗ writable
      end)%I.
End Observer.
