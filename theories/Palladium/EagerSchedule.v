From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Interop NativeExamples.
From SnakeEyes.Palladium Require Import TracedProgram TailService GetattrService
  GetterHeap GetterProgram DoubleRead EagerProgram.

Import Eager.

Module Schedule.
  (* Evaluate the same two calls as the source and predict a private
     log of Echo arguments, most recent first. Neither the public
     evaluator nor the implementation reads the incoming log. *)
  Local Notation world := (access_state * list nat)%type.
  Local Notation operation := (program world nat nat).
  Definition getter kind d : operation := λ v,
    match v.1 with
    | Installed true => (Raised (fault kind),(Replaced,v.2))
    | _ => (Returned d,(Replaced,d::v.2))
    end.
  Definition find kind x n : operation := λ v,
    match access_plan v.1 tt [x;n] with
    | AnswerNow r => (r,v)
    | ForwardCall _ _ => getter kind 14 v
    end.
  Definition complete (d : nat) (r : api_result nat nat) :=
    match AttrService.recover missing (Some d) r with
    | None => r
    | Some (value,_) => Returned value
    end.
  Definition optional kind x n d : operation := λ v,
    let '(r,t) := find kind x n v in (complete d r,t).

  Definition make_call kind make x : operation :=
    if Nat.eqb make 10 then find kind x 6 else
    if Nat.eqb make 3 then find kind x 6 else
    if Nat.eqb make 22 then ret x else λ v, (Raised 7,v).

  Definition outer_call kind read x n d : operation :=
    if Nat.eqb read 10 then optional kind x n d else
    if Nat.eqb read 4 then getter kind x else λ v, (Raised 7,v).

  Definition run kind read x n make : operation :=
    bind (make_call kind make x) (outer_call kind read x n).
  Definition public kind read x n make := erase_trace [] (run kind read x n make).

  Lemma pair_route f x n w :
    dispatch f [x;n] w =
      if Nat.eqb f 10 then PythonFrame (inr (inr tt)) else
      if Nat.eqb f 3 then PythonFrame (inr (inl tt)) else
      if Nat.eqb f 22 then PythonFrame (inl Reads.Pick) else OtherEntry.
  Proof. do 25 (destruct f as [|f]; first done). done. Qed.

  Lemma triple_route f x n d w :
    dispatch f [x;n;d] w =
      if Nat.eqb f 10 then PythonFrame (inr (inr tt)) else
      if Nat.eqb f 4 then PythonFrame (inl Reads.Getter) else
      if Nat.eqb f 3 then PythonFrame (inr (inl tt)) else OtherEntry.
  Proof. do 25 (destruct f as [|f]; first done). done. Qed.

  (* Exactly the same AttributeError from the same getter is handled
     in the outer lookup and escapes while evaluating the default. *)
  Example filter_boundary log :
    run Absent 10 2 6 22 (Installed true,log) = (Returned 2,(Replaced,log)) ∧
    run Other 10 2 6 22 (Installed true,log) = (Raised 7,(Replaced,log)) ∧
    run Absent 10 2 6 10 (Installed true,log) = (Raised 15,(Replaced,log)).
  Proof. by vm_compute. Qed.

  Example saved_default kind log :
    run kind 10 2 6 10 (Installed false,log) = (Returned 13,(Replaced,14::log)) ∧
    run kind 10 2 12 10 (Installed false,log) = (Returned 14,(Replaced,14::log)) ∧
    run kind 10 2 2 10 (Installed false,log) = (Raised 7,(Replaced,14::log)).
  Proof. by vm_compute. Qed.

  (* A caller can pass the getter itself as the outer three-argument
     callable. That runs its body again on receiver 2 in place of a
     descriptor. Treating the name "read" as getattr would lose
     a native call and change the result. *)
  Example rebound_twice kind log :
    run kind 4 2 12 10 (Installed false,log) = (Returned 2,(Replaced,2::14::log)).
  Proof. by vm_compute. Qed.
End Schedule.
