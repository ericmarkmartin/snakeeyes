From Stdlib Require Import String.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Lookup HookOverride RetainedHook
  Interop NativeExamples CallStack Participants CallExecution NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects ExpressionFrame
  ExpressionHook ExpressionRelayHook FrameControl FrameSteps StackProgram StackCallbacks
  SortCheck ServiceUse.

Local Open Scope string_scope.

(* The name operand is a call through a local. This is GetAttr at
   the runtime level. No assumption about a global named getattr. *)
Definition dynamic_name :=
  Expr.GetAttr (Expr.Local "obj")
    (Expr.Call (Expr.Local "relay") [Expr.Local "fetch"]).
Definition name_caller : expression_body string nat :=
  Body 14 ["obj";"relay";"fetch"] (Pools [] []) (Expr.Return dynamic_name).
Definition name_args := [2;10;11].
Definition name_code :=
  [ReadLocal 0;ReadLocal 1;ReadLocal 2;InvokeObject 1;LookupAttribute].

Example dynamic_checked : analyze_frame name_caller 3 = Some name_code.
Proof. reflexivity. Qed.

(* The call result is unknown to the static service planner. *)
Example dynamic_requires_evidence : service_plan name_caller name_args = None.
Proof. reflexivity. Qed.

Definition name_bodies key :=
  match key with CallerFrame => name_caller | ReaderFrame => read_body end.

Definition name_route (f : nat) (xs : list nat) (w : hook_world) : destination python_entry callback :=
  match xs with
  | [] | [_] => callback_route f xs w
  | _ =>
      match w with
      | HookWorld HookInstalled [] =>
          if decide (f = 13 ∧ xs = name_args) then PythonFrame CallerFrame else OtherEntry
      | _ => OtherEntry
      end
  end.

Lemma name_arity f xs w k :
  name_route f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  destruct xs as [|x [|y xs]].
  - apply callback_arity.
  - by exists x.
  - by destruct w as [[] [|a es]]; simpl; repeat case_match.
Qed.

Lemma name_entry f xs w key :
  name_route f xs w = PythonFrame key ->
  xs = (match key with CallerFrame => name_args | ReaderFrame => [] end) ∧ w = hook_start.
Proof.
  destruct xs as [|x [|y xs]].
  - destruct key; last apply callback_reader.
    intros H. by destruct (callback_caller _ _ _ H) as (fn & x & ?).
  - simpl. by repeat case_match.
  - destruct w as [[] [|a es]]; try done.
    cbn [name_route]. case_decide as H; last done. intros [= <-]. by destruct H.
Qed.

Definition name_lookup (fails : bool) :=
  retained_lookup (if fails then propagate_base else plain_hooks).
Definition name_full fails := field_api (name_lookup fails).
Definition name_program fails := stack_program name_route (name_full fails) name_bodies 7.
Definition name_semantics fails := stack_semantics (name_program fails).
Definition name_api fails := replace_calls (name_full fails) (call (name_semantics fails)).
