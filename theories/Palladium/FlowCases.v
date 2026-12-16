From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import Named Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionFrame ExpressionExact FrameExact FrameSteps StackProgram Flow FlowCompiler
  FlowCheck FlowControl FlowRuns FlowProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def choose(x, flag, fn):
       saved = x
       return fn(saved) if flag else saved

   This fast path is restricted to two identified Boolean objects.
   The same object may occupy all three argument positions. *)
Definition bit_object (b : bool) := if b then 2 else 1.
Definition decode_bit (x : nat) :=
  match x with 1 => Some false | 2 => Some true | _ => None end.
Lemma known_bit b : decode_bit (bit_object b) = Some b.
Proof. by destruct b. Qed.

Definition call_saved : Expr.expression string :=
  Expr.Call (Expr.Local "fn") [Expr.Local "saved"].
Definition saving_choice :=
  Flow.Routine 9 ["x";"flag";"fn"] (Pools [] [])
    (Flow.Save "saved" (Expr.Local "x")
      (Flow.Decide (Expr.Local "flag") (Flow.Finish (Expr.Return call_saved))
        (Flow.Finish (Expr.Return (Expr.Local "saved"))))).
Definition saving_routes :=
  BindRoute [ReadLocal 0] (TestRoute [ReadLocal 2]
    (ExitRoute [ReadLocal 3;ReadLocal 0;InvokeObject 1]) (ExitRoute [ReadLocal 0])).

Example checked_choice : object_flow saving_choice 3 = Some saving_routes.
Proof. done. Qed.
Example missing_parameter : object_flow saving_choice 2 = None.
Proof. done. Qed.
Example incompatible_arms :
  object_flow (Flow.Routine 9 ["flag"] (Pools [] [])
    (Flow.Decide (Expr.Local "flag") (Flow.Finish (Expr.Return (Expr.Scalar 0)))
      (Flow.Finish (Expr.Return (Expr.Local "flag"))))) 1 = None.
Proof. done. Qed.

Definition choice_api : expression_runtime unit nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition choice_body (_ : unit) := saving_choice.
Definition choice_args x flag f := [x;bit_object flag;f].
Definition choice_dispatch (f : nat) (xs : list nat) (_ : unit) : destination unit callback :=
  match xs with
  | [_;flag;_] => if Nat.eqb f 10 then
      match decode_bit flag with Some _ => PythonFrame tt | None => OtherEntry end else OtherEntry
  | [_] => if Nat.eqb f 8 then NativeEntry Echo else OtherEntry
  | _ => OtherEntry
  end.
Definition choice_program := flow_program choice_dispatch choice_api decode_bit choice_body 7.
Definition choice_calls := stack_semantics choice_program.
Definition choice_effective := replace_calls choice_api (call choice_calls).
Definition choice_output (x : nat) (flag : bool) f :=
  if flag then if Nat.eqb f 8 then Returned x else Raised 7 else Returned x.

Lemma choice_resolved f xs w :
  choice_dispatch f xs w = PythonFrame tt ->
  ∃ x b fn, xs = choice_args x b fn.
Proof.
  destruct xs as [|x [|flag [|fn [|z xs]]]]; try done.
  - unfold choice_dispatch. by destruct (Nat.eqb f 8).
  - unfold choice_dispatch. destruct (Nat.eqb f 10); last done.
    destruct flag as [|[|[|n]]]; try done; intros.
    + by exists x,false,fn.
    + by exists x,true,fn.
Qed.

Lemma choice_selected x b f w :
  choice_dispatch 10 (choice_args x b f) w = PythonFrame tt.
Proof. by destruct b. Qed.

Lemma chosen_callback f x w :
  effect_at (call choice_calls f [x]) w (choice_output x true f) w.
Proof.
  intros out t. have Hcase : choice_dispatch f [x] w =
    if Nat.eqb f 8 then NativeEntry Echo else OtherEntry
    by done.
  rewrite (call_selected choice_calls _ _ _ _ Hcase).
  unfold choice_output. destruct (Nat.eqb f 8).
  - by apply native_echo_run.
  - by apply native_external_run.
Qed.

Theorem choice_outcome x flag fn w :
  effect_at (call choice_calls 10 (choice_args x flag fn)) w (choice_output x flag fn) w.
Proof.
  intros out t. rewrite (call_selected choice_calls _ _ _ _ (choice_selected x flag fn w))
    /choice_calls /choice_program /flow_program executed_flow /flow_execution.
  have Hlower : is_Some (lower_routine (choice_body tt) (choice_args x flag fn))
    by exists saving_routes.
  have Hsource (post : expression_result nat -> unit -> Prop) :
      evaluate_routine choice_effective decode_bit Possible saving_choice (choice_args x flag fn)
        w post <-> post (tagged_exit ObjectValue (choice_output x flag fn)) w.
  { pose params := body_locals (Flow.header saving_choice) (choice_args x flag fn).
    pose extended := ("saved",ObjectValue x) :: params.
    have Hx : expression_at choice_effective (Flow.table saving_choice) params
      (Expr.Local "x") w (Returned (ObjectValue x)) w by apply exact_local.
    have Hflag : expression_at choice_effective (Flow.table saving_choice) extended
      (Expr.Local "flag") w (Returned (ObjectValue (bit_object flag))) w by apply exact_local.
    cbn [evaluate_routine saving_choice Flow.entry evaluate_flow].
    rewrite Hx /dispatch_exit Hflag /dispatch_exit. destruct flag.
    - apply exact_return. eapply exact_call with (f:=fn) (xs:=[x]).
      + apply exact_local. done.
      + eapply exact_cons; [apply exact_local;done|apply exact_no_args].
      + apply chosen_callback.
    - apply exact_return, exact_local. done. }
  rewrite Hsource. destruct (choice_output x flag fn),out; cbn; naive_solver.
Qed.
