From Stdlib Require Import String ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Attributes Methods Interop NativeExamples
  CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameSteps FrameChecked
  StackProgram SavedGlobalModel SavedGlobalProgram CapturedMethod BoundGraph BoundDescriptor.

Local Open Scope string_scope.

(* The registry stores the original function of each allocated wrapper.
   A subsequent lookup can allocate another wrapper for a new method. *)
Fixpoint registered_method (f : nat) (history : method_history) :=
  match history with
  | [] => None
  | old :: rest =>
      if Nat.eqb f (fresh_wrapper rest) then Some (selected_target old)
      else registered_method f rest
  end.

Lemma registered_record phase history f fn :
  registered_method f history = Some fn ->
  represents_target (method_heap (phase,history)) 0 f (Target fn (Some 2)).
Proof.
  induction history as [|old rest IH]; first done.
  cbn [registered_method]. destruct (Nat.eqb f (fresh_wrapper rest)) eqn:Heq.
  - apply Nat.eqb_eq in Heq as ->. intros [= <-]. apply latest_wrapper.
  - apply Nat.eqb_neq in Heq. intros H.
    change (method_heap (phase,old::rest) !! f = Some (Some (method_record 0 fn 2))).
    unfold method_heap. cbn [fst snd method_rows]. rewrite lookup_insert_ne; [by apply IH|lia].
Qed.

(* def outer(switch, x): return x.target(switch(x))
   def switch(x): return x.trigger
   def original(self, value): return self
   def replacement(self, value): return value() *)
Inductive method_frame := MethodOuter | MethodSwitch | OriginalBody | ReplacementBody
  | BoundForward (fn : nat).
Definition method_result := Expr.Call
  (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)) [switch_call].
Definition method_args := [3;2].
Definition method_bodies key :=
  match key with
  | MethodOuter => Body 9 ["switch";"x"] target_table (Expr.Return method_result)
  | MethodSwitch => global_bodies Switch
  | OriginalBody => Body 6 ["self";"value"] (Pools [] []) (Expr.Return (Expr.Local "self"))
  | ReplacementBody => Body 17 ["self";"value"] (Pools [] [])
      (Expr.Return (Expr.Call (Expr.Local "value") []))
  | BoundForward fn => method_adapter 18 ["value"] (Target fn (Some 2))
  end.
Definition method_api := ExpressionRuntime (λ _, impossible_effect) (generic_get method_attributes)
  (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).

Definition method_dispatch (f : nat) (xs : list nat) (w : method_world)
    : destination method_frame callback :=
  if bool_decide (f = 10 ∧ xs = method_args) then PythonFrame MethodOuter else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame MethodSwitch else
  if bool_decide (f = 5 ∧ length xs = 2) then PythonFrame OriginalBody else
  if bool_decide (f = 8 ∧ length xs = 2) then PythonFrame ReplacementBody else
  if bool_decide (length xs = 1) then
    match registered_method f w.2 with
    | Some fn => PythonFrame (BoundForward fn)
    | None => OtherEntry
    end
  else OtherEntry.
Definition method_program := stack_program method_dispatch method_api method_bodies 7.
Definition method_calls := stack_semantics method_program.
Definition actual_method := replace_calls method_api (call method_calls).

Lemma method_python f xs w key :
  method_dispatch f xs w = PythonFrame key ->
    match key with
    | MethodOuter => f = 10 ∧ xs = method_args
    | MethodSwitch => f = 3 ∧ xs = [2]
    | OriginalBody => f = 5 ∧ length xs = 2
    | ReplacementBody => f = 8 ∧ length xs = 2
    | BoundForward fn => length xs = 1 ∧ registered_method f w.2 = Some fn
    end.
Proof.
  rewrite /method_dispatch. do 4 (case_bool_decide; first by intros [= <-]).
  case_bool_decide; last done. destruct (registered_method _ _) as [fn|]; last done.
  by intros [= <-].
Qed.

Lemma method_native f xs w key :
  method_dispatch f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /method_dispatch. repeat case_bool_decide; try discriminate.
  by destruct (registered_method _ _).
Qed.

Lemma dispatch_wrapper phase old history arg :
  method_dispatch (fresh_wrapper history) [arg] (phase,old::history) =
    PythonFrame (BoundForward (selected_target old)).
Proof.
  rewrite /method_dispatch.
  do 4 (rewrite bool_decide_false; last (unfold fresh_wrapper; intros [H _]; lia)).
  rewrite bool_decide_true; last done.
  cbn [snd registered_method]. by rewrite Nat.eqb_refl.
Qed.

Example wrong_wrapper_arity phase history :
  method_dispatch (fresh_wrapper history) [] (phase,phase::history) = OtherEntry.
Proof. reflexivity. Qed.
