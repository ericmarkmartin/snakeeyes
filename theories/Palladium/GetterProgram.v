From Stdlib Require Import String ZArith PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants CallExecution
  NativeExamples NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine FrameSteps StackProgram
  Flow FlowCheck FlowControl ParticipantSum TailService
  DescriptorPlan DescriptorFlow SavedGlobalModel GetterHeap GetterModel.

Local Open Scope string_scope.
Local Open Scope nat_scope.

Inductive access_frame := ReadLiteral | ReadVariable | ReadAgain | GetField.

(* def reader(obj): return obj.field
   def twice(obj):
       saved = obj.field
       return obj.field
   def getter(descriptor, obj, owner): return target(descriptor)

   ReadVariable uses the same runtime operation with a name supplied
   by the caller. It assumes nothing about a global named getattr.
   The name target is resolved dynamically. *)
Definition access_expr := Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0).
Definition access_source key :=
  let table := Pools [3] read_names in
  let finish := Flow.Finish (Expr.Return access_expr) in
  match key with
  | ReadLiteral => Flow.Routine 9 ["obj"] table finish
  | ReadVariable => Flow.Routine 23 ["obj";"name"] table
      (Flow.Finish (Expr.Return (Expr.GetAttr (Expr.Local "obj") (Expr.Local "name"))))
  | ReadAgain => Flow.Routine 25 ["obj"] table (Flow.Save "saved" access_expr finish)
  | GetField => Flow.Routine 5 ["descriptor";"obj";"owner"] (Pools [] target_names)
      (Flow.Finish (Expr.Return (Expr.Call (Expr.Global 0) [Expr.Local "descriptor"])))
  end.
Definition access_bodies key :=
  match key with GetField => access_source key | _ => lower_access 0 (access_source key) end.
Definition access_arity key := length (Flow.parameters (access_source key)).
Definition access_code key :=
  match key with
  | ReadLiteral => ExitRoute [LoadConstant 0;ReadLocal 0;LoadNameLiteral 0;InvokeObject 2]
  | ReadVariable => ExitRoute [LoadConstant 0;ReadLocal 0;ReadLocal 1;InvokeObject 2]
  | ReadAgain => BindRoute [LoadConstant 0;ReadLocal 0;LoadNameLiteral 0;InvokeObject 2]
      (ExitRoute [LoadConstant 0;ReadLocal 1;LoadNameLiteral 0;InvokeObject 2])
  | GetField => ExitRoute [LoadNameLiteral 0;ResolveGlobal;ReadLocal 0;InvokeObject 1]
  end.

Lemma checked_access key :
  object_flow (access_bodies key) (access_arity key) = Some (access_code key).
Proof. by destruct key. Qed.

Definition access_function (key : access_frame) :=
  match key with ReadLiteral => 10 | ReadVariable => 22 | ReadAgain => 24 | GetField => 4 end.
Definition access_table f :=
  match f with
  | 10 => Some ReadLiteral | 22 => Some ReadVariable
  | 24 => Some ReadAgain | 4 => Some GetField | _ => None
  end.
Definition access_dispatch f (xs : list nat) (_ : access_state)
    : destination (access_frame + unit) callback :=
  match access_table f with
  | Some key =>
      if Nat.eqb (length xs) (access_arity key) then PythonFrame (inl key) else OtherEntry
  | None =>
      if Nat.eqb f 3 then PythonFrame (inr tt)
      else if (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool then NativeEntry Echo
      else OtherEntry
  end.

Lemma access_arity_required f xs w key :
  access_dispatch f xs w = PythonFrame (inl key) -> length xs = access_arity key.
Proof.
  unfold access_dispatch. destruct (access_table f) as [b|].
  - destruct (Nat.eqb _ _) eqn:H; last done. intros [= <-]. by apply Nat.eqb_eq.
  - by destruct (Nat.eqb f 3), (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool.
Qed.

Lemma selected_access key xs w :
  length xs = access_arity key ->
  access_dispatch (access_function key) xs w = PythonFrame (inl key).
Proof. intros H. rewrite /access_dispatch H. by destruct key. Qed.

Lemma access_unary f xs w key :
  access_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  unfold access_dispatch. destruct (access_table f) as [b|].
  - by destruct (Nat.eqb _ _).
  - destruct (Nat.eqb f 3), (Nat.eqb f 8); destruct xs as [|x [|y ys]]; try done; eauto.
Qed.

Definition access_api := ExpressionRuntime access_target (λ _ _, impossible_effect)
  (λ _ _, impossible_effect) 1000%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition no_bits (_ : nat) := @None bool.
Definition access_plan := descriptor_plan access_model 7 15.
Definition access_python := flow_participant access_api no_bits access_bodies.
Definition access_service := tail_service access_plan.
Definition access_host := participant_sum access_python access_service.
Definition access_native := callbacks (W:=access_state) (reject_call 7).
Definition access_stack := mixed access_dispatch access_host access_native.
Definition access_semantics := stack_semantics access_stack.
Definition access_calls := call access_semantics.
Definition access_effective := replace_calls access_api access_calls.
