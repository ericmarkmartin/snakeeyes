From Stdlib Require Import String ZArith PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Interop CallStack Participants
  CallExecution NativeExamples NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame
  FrameControl FrameSteps StackProgram ParticipantSum DescriptorPlan DescriptorLower
  SavedGlobalModel GetterHeap GetterModel GetterProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Module Reads.
  (* def both(pick, read, x):
         return pick(read(x, "field"), read(x, "field"))
     Here read is an ordinary positional argument. Function 3 is a
     registered pair lookup. Function 22 can replace it, even when
     pick and read are the same object. *)
  Inductive frame := Both | Pick | Getter.
  Definition table := Pools [3] read_names.
  Definition access := Expr.Call (Expr.Local "read") [Expr.Local "x"; Expr.NameLiteral 0].
  Definition expression := Expr.Call (Expr.Local "pick") [access;access].
  Definition pick (first : bool) := Expr.Local (if first then "a" else "b").
  Definition getter := Expr.Call (Expr.Global 0) [Expr.Local "descriptor"].
  Definition bodies first key :=
    match key with
    | Both => Body 25 ["pick";"read";"x"] table (Expr.Return expression)
    | Pick => Body 23 ["a";"b"] table (Expr.Return (pick first))
    | Getter => Body 5 ["descriptor";"obj";"owner"] (Pools [] target_names)
        (Expr.Return getter)
    end.

  Definition operand := [ReadLocal 1;ReadLocal 2;LoadNameLiteral 0;InvokeObject 2].
  Definition lowered (first : bool) key :=
    match key with
    | Both => ReadLocal 0 :: operand ++ operand ++ [InvokeObject 2]
    | Pick => [ReadLocal (if first then 0 else 1)]
    | Getter => [LoadNameLiteral 0;ResolveGlobal;ReadLocal 0;InvokeObject 1]
    end.
  Definition count key := match key with Pick => 2 | _ => 3 end.
  Lemma checked first key xs :
    length xs = count key -> lower_frame (bodies first key) xs = Some (lowered first key).
  Proof.
    intros H. rewrite /lower_frame H. by destruct key,first.
  Qed.

  Definition function key := match key with Both => 24 | Pick => 22 | Getter => 4 end.
  Definition identify (f : nat) :=
    match f with 24 => Some Both | 22 => Some Pick | 4 => Some Getter | _ => None end.
  Definition dispatch f (xs : list nat) (_ : access_state) : destination (frame + unit) callback :=
    match identify f with
    | Some key => if Nat.eqb (length xs) (count key) then PythonFrame (inl key) else OtherEntry
    | None => if Nat.eqb f 3 then PythonFrame (inr tt) else
        if (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool then NativeEntry Echo else OtherEntry
    end.

  Lemma required f xs w key :
    dispatch f xs w = PythonFrame (inl key) -> length xs = count key.
  Proof.
    unfold dispatch. destruct (identify f) as [label|].
    - destruct (Nat.eqb _ _) eqn:H; last done. intros [= <-]. by apply Nat.eqb_eq.
    - by destruct (Nat.eqb f 3), (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool.
  Qed.

  Lemma selected key xs w :
    length xs = count key -> dispatch (function key) xs w = PythonFrame (inl key).
  Proof. intros H. rewrite /dispatch H. by destruct key. Qed.

  Lemma unary f xs w key : dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
  Proof.
    unfold dispatch. destruct (identify f) as [label|].
    - by destruct (Nat.eqb _ _).
    - destruct (Nat.eqb f 3), (Nat.eqb f 8); destruct xs as [|x [|y ys]]; try done; eauto.
  Qed.

  Definition python first := frame_participant access_api (bodies first).
  Definition host first := participant_sum (python first) access_service.
  Definition stack first := mixed dispatch (host first) access_native.
  Definition semantics first := stack_semantics (stack first).
  Definition calls first := call (semantics first).
  Definition active first := replace_calls access_api (calls first).
  Definition fields first := generic_get (access_attrs (calls first)).
  Definition view first := with_lookup (active first) (fields first).
End Reads.

Import Reads.

(* Receiving an argument result transfers a distinct root to the
   caller. The second operand runs in the actual first successor
   world while the first result and the picker remain suspended. *)
Definition read_pair first chooser read x :=
  chain (calls first read [x;6]) (λ a,
  chain (calls first read [x;6]) (λ b,
    calls first chooser [a;b])).
