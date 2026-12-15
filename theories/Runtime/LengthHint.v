From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import base decidable numbers.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length LengthConversion
  ExceptionFilter.
Local Open Scope Z_scope.

(* An internal protocol used after acquiring an iterator. Calling the
   length slot, looking up a special method, calling the bound method
   and validating its result are separate callback boundaries. *)
Inductive hint_view := Declined | Integer (n : Z) | NotInteger.

Record hint_protocol (W O E : Type) (maximum : Z) := HintProtocol {
  try_length : O -> effect W (option (length_value maximum)) E;
  lookup_hint : O -> effect W (option O) E;
  call_hint : O -> effect W O E;
  classify_hint : W -> O -> hint_view;
  type_error : E -> bool;
  dismiss : E -> W -> W -> Prop;
  bad_type : O -> W -> E -> W -> Prop;
  invalid_length : length_fault -> W -> E -> W -> Prop;
  release_hint : O -> option E -> W -> W -> Prop
}.
Arguments HintProtocol {W O E maximum} _ _ _ _ _ _ _ _ _.
Arguments try_length {W O E maximum} _.
Arguments lookup_hint {W O E maximum} _.
Arguments call_hint {W O E maximum} _.
Arguments classify_hint {W O E maximum} _.
Arguments type_error {W O E maximum} _.
Arguments dismiss {W O E maximum} _.
Arguments bad_type {W O E maximum} _.
Arguments invalid_length {W O E maximum} _.
Arguments release_hint {W O E maximum} _.

(* Presence is tested before trying ordinary length. If there is no
   slot, the caller can skip the missing-length exception entirely. *)
Definition probe {W O E : Type} {maximum : Z} (has : W -> O -> bool)
    (measure : O -> effect W (length_value maximum) E) x :
    effect W (option (length_value maximum)) E :=
  λ w, if has w x then optional_result (measure x) w else succeed None w.

Section Estimate.
  Context {W O E : Type} {maximum : Z}.
  Variable m : hint_protocol W O E maximum.
  Variable default : length_value maximum.
  Local Notation len := (length_value maximum).
  Local Notation drop := (release_hint m).
  Local Notation fail := (invalid_length m).
  Local Notation matches := (type_error m).
  Local Notation clear := (dismiss m).

  (* Signed narrowing precedes checking for a negative result. This
     matters below PY_SSIZE_T_MIN. Even a negative integer of enormous
     magnitude reports overflow with its temporary still live. *)
  Definition inspect value view : effect W len E :=
    match view with
    | Declined => cleanup drop value (succeed default)
    | NotInteger => cleanup drop value (reject (bad_type m value))
    | Integer n => if n <? -(maximum+1)
        then cleanup drop value (reject (fail LengthOverflow))
        else finish_length maximum drop fail (value,n)
    end.

  Definition convert value : effect W len E := λ w, inspect value (classify_hint m w value) w.
  Definition convert_optional value : effect W len E :=
    match value with None => succeed default | Some v => convert v end.

  (* Drop the bound method before filtering an exception raised by
     the call. A type error during result validation is never filtered. *)
  Definition call method :=
    catch_missing matches clear (cleanup drop method (call_hint m method)).
  Definition invoke method := chain (call method) convert_optional.
  Definition invoke_optional method : effect W len E :=
    match method with None => succeed default | Some bound => invoke bound end.
  Definition search x := chain (lookup_hint m x) invoke_optional.

  Definition primary x := filter_exception matches clear (try_length m x).
  Definition secondary x known : effect W len E :=
    match known with
    | Some n => succeed n
    | None => search x
    end.
  Definition estimate x := chain (primary x) (secondary x).
End Estimate.
