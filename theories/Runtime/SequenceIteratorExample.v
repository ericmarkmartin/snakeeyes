From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From Stdlib Require Import ZArith.
From SnakeEyes.Runtime Require Import Length LengthHint Indexed Collections WithIterator OnError.
From SnakeEyes.Runtime Require Import SequenceIterator EffectProgram HintProgram.
From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import HintExample IteratorProgram.
Import ListNotations.

(* A script marks capture timing by returning true only in the state
   just after acquiring the iterator. Every estimating callback changes
   the log, so a late capture would expose a different transition. *)
Inductive phase := BeginFails | ServiceFails | Succeeds | ReserveFails | Self.
Definition open_it phase src : program world obj obj := λ w,
  (match phase with
   | BeginFails => Raised Other
   | Self => Returned src
   | _ => Returned Iterator
   end, Open :: w).

Definition snapshot (w : world) (_ : obj) : bool :=
  match w with Open :: _ => true | _ => false end.

Definition defaults kind := match kind with ListPayload => eight | TuplePayload => ten end.
Definition reserve phase : program world obj obj := λ w,
  (match phase with ReserveFails => Raised Overflow | _ => Returned Target end, Reserve :: w).

Definition push phase (_ _ : obj) (early : bool) (n : length_value maximum) :
    program world unit obj := λ w,
  (if early then match phase with ServiceFails => Raised Other | _ => Returned tt end
   else Raised TypeFault, Consume (length_Z n) :: w).

Definition tuples phase (_ : obj) (n : length_value maximum) :
    program world obj obj := λ w,
  let started := Reserve :: w in
  let done := Consume (length_Z n) :: started in
  match phase with
  | ReserveFails => (Raised Overflow, started)
  | ServiceFails => (Raised Other, Release Target (Some Other) :: done)
  | _ => (Returned Target,done)
  end.

Definition plan phase r : iterator_program world obj bool obj maximum :=
  IteratorProgram (open_it phase) snapshot (scenario r) defaults
    (reserve phase) (push phase) (tuples phase).

Definition execute phase r kind := IteratorProgram.run (plan phase r) kind Source [].
Definition observe phase r kind :=
  let answer := execute phase r kind in (answer.1, rev answer.2).

Example failed_acquisition :
  observe BeginFails Missing ListPayload =
    (Raised Other, [Reserve; Open; Release Target (Some Other)]) /\
  observe BeginFails Missing TuplePayload = (Raised Other, [Open]) /\
  observe ReserveFails Ordinary ListPayload = (Raised Overflow, [Reserve]) /\
  observe ReserveFails Ordinary TuplePayload =
    (Raised Overflow, [Open; Measure; Reserve; Release Iterator (Some Overflow)]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example early_failure :
  observe Succeeds LookupFails ListPayload = (Raised TypeFault,
    [Reserve; Open; Lookup; Release Iterator (Some TypeFault); Release Target (Some TypeFault)]) /\
  observe Succeeds LookupFails TuplePayload =
    (Raised TypeFault, [Open; Lookup; Release Iterator (Some TypeFault)]) /\
  observe Self Alias ListPayload = (Raised TypeFault,
    [Reserve; Open; Lookup; Invoke; Release Source None; Report TypeFault;
      Release Source (Some TypeFault); Release Source (Some TypeFault);
      Release Target (Some TypeFault)]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example worker_failure :
  observe ServiceFails Missing ListPayload = (Raised Other,
    [Reserve; Open; Lookup; Consume 8; Release Iterator (Some Other); Release Target (Some Other)]) /\
  observe ServiceFails Missing TuplePayload = (Raised Other,
    [Open; Lookup; Reserve; Consume 10; Release Target (Some Other); Release Iterator (Some Other)]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example normal_completion :
  observe Succeeds Reentered ListPayload = (Returned Target,
    [Reserve; Open; Measure; Clear TypeFault; Lookup; Invoke; Release Method None;
     Release Value None; Consume 2; Release Iterator None]) /\
  observe Self (CallFails TypeFault) TuplePayload = (Returned Target,
    [Open; Lookup; Invoke; Release Method (Some TypeFault); Clear TypeFault;
     Reserve; Consume 10; Release Source None]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Lemma known_iteration phase r kind :
  effect_at (collect_iterator (IteratorProgram.model (plan phase r)) kind Source) []
    (execute phase r kind).1 (execute phase r kind).2.
Proof. exact (IteratorProgram.run_ok (plan phase r) kind Source []). Qed.
