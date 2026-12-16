From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Interop NativeExamples NativeStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionLength FrameBuiltin
  FrameSteps StackProgram LengthSpecialize SavedGlobalModel SavedGlobalProgram BoxedModel.

Local Open Scope string_scope.

(* def run(switch, x): return target(switch(x))
   The ordinary entry and the guarded one share a code object and
   name pool. The latter may select a specialized body at dispatch.
   The target can be the original callable, Echo or unknown. *)
Definition length_call := global_unary 0 switch_call.
Definition length_args := [3;2].
Definition capture_target (specialize : bool) w :=
  if specialize then Some (selected_target w) else None.
Definition target_snapshot (captured : option nat) :=
  LengthSnapshot (λ name, if Nat.eqb name 12 then captured else None) (Nat.eqb 5).
Inductive boxed_label := LengthCaller (captured : option nat) | LengthSwitch | LengthBuiltin.
Definition boxed_bodies label :=
  match label with
  | LengthCaller captured => Body 9 ["switch";"x"] target_table
      (specialize_length target_table (target_snapshot captured) length_call)
  | LengthSwitch => global_bodies Switch
  | LengthBuiltin => boxed_length_body 6
  end.
Definition boxed_dispatch specialize (f : nat) (xs : list nat) (w : binding_state)
    : destination boxed_label callback :=
  if bool_decide (f = 10 ∧ xs = length_args) then
    PythonFrame (LengthCaller (capture_target specialize w)) else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame LengthSwitch else
  if bool_decide (f = 5 ∧ length xs = 1) then PythonFrame LengthBuiltin else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.
Definition boxed_program optimize mode :=
  stack_program (boxed_dispatch optimize) (boxed_api mode) boxed_bodies 7.
Definition boxed_calls optimize mode := stack_semantics (boxed_program optimize mode).
Definition effective_boxed optimize mode :=
  replace_calls (boxed_api mode) (call (boxed_calls optimize mode)).

Lemma boxed_python opt f xs w key :
  boxed_dispatch opt f xs w = PythonFrame key ->
    match key with
    | LengthCaller captured => f = 10 ∧ xs = length_args ∧ captured = capture_target opt w
    | LengthSwitch => f = 3 ∧ xs = [2]
    | LengthBuiltin => f = 5 ∧ length xs = 1
    end.
Proof.
  rewrite /boxed_dispatch. repeat case_bool_decide; try discriminate; intros [= <-]; naive_solver.
Qed.

Lemma boxed_native opt f xs w key :
  boxed_dispatch opt f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /boxed_dispatch. repeat case_bool_decide; try discriminate.
  intros _. destruct xs as [|x [|y xs]]; simpl in *; eauto; naive_solver.
Qed.

Example inline_original abort :
  body_statement (boxed_bodies (LengthCaller (capture_target true (original_binding abort)))) =
    explicit_length switch_call.
Proof. by destruct abort. Qed.

Example keep_shadowed :
  body_statement (boxed_bodies (LengthCaller (capture_target true EchoInstalled))) = length_call.
Proof. reflexivity. Qed.

Example keep_dynamic w :
  body_statement (boxed_bodies (LengthCaller (capture_target false w))) = length_call.
Proof. reflexivity. Qed.

(* This evidence comes from the selected implementation's execution,
   independently of the caller's choice of specialization. *)
Theorem observed_callable opt mode : builtin_length (effective_boxed opt mode) cached_ints 5.
Proof.
  apply (length_from_dispatch (boxed_dispatch opt) (boxed_api mode) boxed_bodies
    (callbacks (reject_call 7)) cached_ints 5 LengthBuiltin 6); done.
Qed.

Theorem observed_evidence opt mode specialize w :
  length_evidence (effective_boxed opt mode) cached_ints
    (target_snapshot (capture_target specialize w)) w.
Proof.
  intros name f Hget Hallowed.
  change (Nat.eqb 5 f = true) in Hallowed. apply Nat.eqb_eq in Hallowed as <-.
  cbn [target_snapshot observed_binding] in Hget.
  destruct (Nat.eqb_spec name 12) as [Hname|]; last done. subst name.
  unfold capture_target in Hget. destruct specialize; last done. injection Hget as Hget.
  split; last apply observed_callable. have Hread := target_at w. by rewrite Hget in Hread.
Qed.
