From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution NativeExamples.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine FrameSteps
  Flow FlowCheck FlowControl ParticipantSum DescriptorFlow SavedGlobalModel GetterHeap GetterProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* def sample(pick, obj, use):
       return pick(obj.field, use(obj.field))

   def first(left, right): return left
   def second(left, right): return right

   The receiver, getter and class edit are the same as in GetterProgram.
   The installed version of pick uses second. The edit switches it to
   first. Its identity stays 22 throughout argument evaluation. Both
   code objects are available to the frame registry. *)
Inductive operand_frame := Sample | Pick (first : bool) | ReadThrough.
Definition outer_call := Expr.Call (Expr.Local "pick")
  [access_expr; Expr.Call (Expr.Local "use") [access_expr]].
Definition sample_source := Flow.Routine 9 ["pick";"obj";"use"] (Pools [3] read_names)
  (Flow.Finish (Expr.Return outer_call)).
Definition pick_source (first : bool) :=
  Flow.Routine (if first then 23 else 25) ["left";"right"] (Pools [] read_names)
    (Flow.Finish (Expr.Return (Expr.Local (if first then "left" else "right")))).
Definition operand_bodies key :=
  match key with
  | Sample => lower_access 0 sample_source
  | Pick first => pick_source first
  | ReadThrough => access_source GetField
  end.
Definition operand_arity key := length (Flow.parameters (operand_bodies key)).
Definition field_ops := [LoadConstant 0;ReadLocal 1;LoadNameLiteral 0;InvokeObject 2].
Definition sample_ops := [ReadLocal 0] ++ field_ops ++ [ReadLocal 2] ++ field_ops ++
  [InvokeObject 1;InvokeObject 2].
Definition operand_code key :=
  match key with
  | Sample => ExitRoute sample_ops
  | Pick first => ExitRoute [ReadLocal (if first then 0 else 1)]
  | ReadThrough => access_code GetField
  end.

Lemma operand_checked key :
  object_flow (operand_bodies key) (operand_arity key) = Some (operand_code key).
Proof. by destruct key as [|[]|]. Qed.

Definition picks_first w := match w with Installed _ => false | Replaced => true end.
Definition picked w (x y : nat) := if picks_first w then x else y.
Definition operand_registry w f :=
  match f with
  | 10 => Some Sample
  | 22 => Some (Pick (picks_first w))
  | 4 => Some ReadThrough
  | _ => None
  end.
Definition operand_dispatch f (xs : list nat) w
    : destination (operand_frame + unit) callback :=
  match operand_registry w f with
  | Some key =>
      if Nat.eqb (length xs) (operand_arity key) then PythonFrame (inl key) else OtherEntry
  | None =>
      if Nat.eqb f 3 then PythonFrame (inr tt)
      else if (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool then NativeEntry Echo
      else OtherEntry
  end.

Lemma operand_dispatch_arity f xs w key :
  operand_dispatch f xs w = PythonFrame (inl key) -> length xs = operand_arity key.
Proof.
  unfold operand_dispatch. destruct (operand_registry w f) as [k|].
  - destruct (Nat.eqb _ _) eqn:H; last done. intros [= <-]. by apply Nat.eqb_eq.
  - by destruct (Nat.eqb f 3), (Nat.eqb f 8 && Nat.eqb (length xs) 1)%bool.
Qed.

Lemma operand_unary f xs w key :
  operand_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  unfold operand_dispatch. destruct (operand_registry w f); first by destruct (Nat.eqb _ _).
  destruct (Nat.eqb f 3), (Nat.eqb f 8); destruct xs as [|x [|y ys]]; try done; eauto.
Qed.

Definition operand_python := flow_participant access_api no_bits operand_bodies.
Definition operand_host := participant_sum operand_python access_service.
Definition operand_stack := mixed operand_dispatch operand_host access_native.
Definition operand_semantics := stack_semantics operand_stack.
Definition operand_calls := call operand_semantics.
Definition operand_effective := replace_calls access_api operand_calls.
Definition operand_user (abort : bool) := if abort then 11 else 8.
Definition sample_args abort := [22;2;operand_user abort].
