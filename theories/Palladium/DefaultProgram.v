From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Metadata Attributes VectorArguments Interop
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  ParameterFrames KeywordPack KeywordExpression KeywordNative KeywordNativeRuns DefaultModel
  SavedGlobalModel.

Local Open Scope string_scope.

(* def caller(choose):
       return choose(target=receiver.trigger)
   def choose(target, trigger=old_default):
       return target.trigger(trigger)
   def echo(x):
       return x

   Before invocation the first read returns receiver and selects
   defaults tuple 16. In the callee the second read returns echo
   and reinstalls tuple 15. A getter may also raise after writing. *)
Inductive default_frame := DefaultMain | DefaultSelect | DefaultEcho.
Definition site_constants := [8;2;13].
Definition site_pool := Pools site_constants target_names.
Definition read_before_call : Expr.expression string :=
  Expr.GetAttr (Expr.Constant 1) (Expr.Constant 2).
Definition call_site :=
  KeywordCall (Expr.Local "choose") [] [(0,read_before_call)].
Definition caller_expression := emit_keywords 0 call_site.
Definition choose_table := Pools [] trigger_names.
Definition read_in_body : Expr.expression string :=
  Expr.GetAttr (Expr.Local "target") (Expr.NameLiteral 0).

Definition default_bodies frame :=
  match frame with
  | DefaultMain => Body 9 ["choose"] site_pool (Expr.Return caller_expression)
  | DefaultSelect => Body 4 ["target";"trigger"] choose_table
      (Expr.Return (Expr.Call read_in_body [Expr.Local "trigger"]))
  | DefaultEcho => Body 6 ["x"] (Pools [] []) (Expr.Return (Expr.Local "x"))
  end.

Lemma declared_layout :
  default_layout = parameter_signature Metadata.ascii 0 (default_bodies DefaultSelect).
Proof. done. Qed.

Lemma checked_site : lower_keywords site_pool 0 call_site = Some caller_expression.
Proof. done. Qed.

Example repeated_keyword :
  let table := Pools site_constants [(12,target_key);(19,target_key)] in
  let site := KeywordCall (Expr.Local "choose") [] [(0,read_before_call);(1,read_before_call)] in
  lower_keywords table 0 site = None.
Proof. done. Qed.
Example missing_keyword :
  lower_keywords site_pool 0 (KeywordCall (Expr.Local "choose") [] [(1,read_before_call)]) = None.
Proof. done. Qed.
Example missing_adapter : lower_keywords site_pool 3 call_site = None.
Proof. done. Qed.

Definition default_dispatch (f : nat) (xs : list nat) (_ : default_world)
    : destination default_frame keyword_shape :=
  if bool_decide (f = 10 ∧ xs = [3]) then PythonFrame DefaultMain else
  if bool_decide (f = 3 ∧ length xs = 2 ∧ head xs = Some 2) then PythonFrame DefaultSelect else
  if bool_decide (f = 5 ∧ length xs = 1) then PythonFrame DefaultEcho else
  if bool_decide (f = 8) then NativeEntry (site_shape call_site) else OtherEntry.
Definition default_api :=
  ExpressionRuntime (λ _, impossible_effect) (generic_get default_attribute)
    (λ _ _, impossible_effect) 100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition default_python := frame_participant default_api default_bodies.
Definition default_adapter := keyword_participant default_strings default_signature 7.
Definition default_program := mixed default_dispatch default_python default_adapter.
Definition default_calls := stack_semantics default_program.
Definition actual_defaults := replace_calls default_api (call default_calls).
Definition selected_defaults :=
  fixed_keywords default_strings default_signature 7 default_dispatch default_python.

Lemma default_frame_shape f xs w key :
  default_dispatch f xs w = PythonFrame key ->
  match key with
  | DefaultMain => f = 10 ∧ xs = [3]
  | DefaultSelect => f = 3 ∧ ∃ x, xs = [2;x]
  | DefaultEcho => f = 5 ∧ ∃ x, xs = [x]
  end.
Proof.
  rewrite /default_dispatch. repeat case_bool_decide; try discriminate;
    intros [= <-]; try done.
  - destruct xs as [|x [|y [|z xs]]]; cbn in *; try naive_solver.
  - destruct xs as [|x [|y xs]]; cbn in *; naive_solver.
Qed.

Lemma registered_site :
  provides_adapter actual_defaults selected_defaults 8 (site_shape call_site).
Proof.
  apply installed_keywords; first done. intros xs w.
  unfold default_dispatch. repeat case_bool_decide; naive_solver.
Qed.
