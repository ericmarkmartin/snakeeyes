From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameSteps StackProgram
  SortCheck Normalize BlockProgram SavedGlobalModel SavedGlobalProgram.

Local Open Scope string_scope.

(* def outer(thunk): return target(thunk)
   def thunk(): return captured_echo(captured_x.trigger)

   The pool captures Echo and the receiver by identity. Resolving target
   reads the global namespace each time. In this registry, 5 names Relay
   before the descriptor writes Echo 8 into target. *)
Inductive relay_frame := RelayOuter | RelayThunk.
Definition relay_captures := [8;2].
Definition relay_table := Pools relay_captures trigger_names.
Definition relay_read : Expr.expression string :=
  Expr.GetAttr (Expr.Constant 1) (Expr.NameLiteral 0).
Definition relay_bodies key :=
  match key with
  | RelayOuter => Body 9 ["thunk"] target_table
      (Expr.Return (Expr.Call (Expr.Global 0) [Expr.Local "thunk"]))
  | RelayThunk => Body 4 [] relay_table
      (Expr.Return (Expr.Call (Expr.Constant 0) [relay_read]))
  end.

Definition relay_dispatch (f : nat) (xs : list nat) (_ : binding_state)
    : destination relay_frame callback :=
  match xs with
  | [] => if bool_decide (f = 3) then PythonFrame RelayThunk else OtherEntry
  | [_] => if bool_decide (f = 10) then PythonFrame RelayOuter else
           if bool_decide (f = 5) then NativeEntry Relay else
           if bool_decide (f = 8) then NativeEntry Echo else OtherEntry
  | _ => OtherEntry
  end.
Definition relay_source := stack_program relay_dispatch binding_api relay_bodies 7.
Definition relay_calls := stack_semantics relay_source.
Definition actual_relay := replace_calls binding_api (call relay_calls).
Definition relay_lowered := block_program relay_dispatch binding_api
  (λ k, normalize_body (relay_bodies k)) 7.

Lemma relay_native f xs w k :
  relay_dispatch f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  destruct xs as [|x [|y xs]]; [|by exists x|done].
  unfold relay_dispatch. by case_bool_decide.
Qed.

Lemma relay_python f xs w k :
  relay_dispatch f xs w = PythonFrame k ->
  match k with
  | RelayOuter => f = 10 ∧ ∃ x, xs = [x]
  | RelayThunk => f = 3 ∧ xs = []
  end.
Proof.
  destruct xs as [|x [|y xs]]; last done.
  - unfold relay_dispatch. case_bool_decide; last done. by intros [= <-].
  - unfold relay_dispatch. case_bool_decide; last by repeat case_bool_decide.
    intros [= <-]. split; first done. by exists x.
Qed.

Lemma relay_analyzed f xs w k :
  relay_dispatch f xs w = PythonFrame k ->
  is_Some (analyze_frame (relay_bodies k) (length xs)).
Proof.
  intros Hsel. apply relay_python in Hsel.
  destruct k; [destruct Hsel as [_ [x ->]]|destruct Hsel as [_ ->]]; by eexists; reflexivity.
Qed.
