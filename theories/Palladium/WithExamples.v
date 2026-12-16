From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CodeNames Text.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFields ExpressionCalls ExpressionMachine ExpressionFrame OperandSort
  WithSource WithCheck SavedGlobalModel GetterHeap ManagerHeap.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* with x as x: return body(x)
   with x.field as x: return body(x)
   The local x after entry must refer to the entered value. The
   original x remains a separate rooted input even when it aliases. *)
Inductive header_form := DirectHeader | FieldHeader.
Definition header_expression form :=
  match form with
  | DirectHeader => Expr.Local "x"
  | FieldHeader => Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)
  end.
Definition header_identity form := match form with DirectHeader => 20 | FieldHeader => 21 end.
Definition timed_source form :=
  WithReturn (header_expression form) "x"
    (Body (header_identity form) ["x";"body"] (Pools [] read_names)
      (return_call "body" "x")).
Definition timed_code form :=
  WithCode (match form with DirectHeader => [ReadLocal 0]
    | FieldHeader => [ReadLocal 0;LoadNameLiteral 0;LookupAttribute] end)
    [ReadLocal 2;ReadLocal 0;InvokeObject 1].

Lemma checked_header form : object_with (timed_source form) 2 = Some (timed_code form).
Proof. by destruct form. Qed.
Lemma header_names form w :
  code_table (manager_heap w) (header_identity form) 0 10 (name_ids read_names) ∧
  payload access_strings w 6 = Some read_key.
Proof.
  split; last exact (proj2 (name_payload _ _ _ 0 6 read_key (proj1 (access_names w)) eq_refl)).
  destruct form; by exists (global_plain [10]),(global_names [6]).
Qed.

Example unknown_target :
  object_with (WithReturn (Expr.Local "missing") "x" (suite (timed_source DirectHeader))) 2 = None.
Proof. done. Qed.
Example scalar_manager_rejected :
  analyze_with (WithReturn (Expr.RawLength (Expr.Local "x")) "x"
    (suite (timed_source DirectHeader))) 2 = None.
Proof. done. Qed.
Example scalar_suite_checked :
  let raw := WithReturn (Expr.Local "x") "v"
    (Body 20 ["x"] (Pools [] read_names) (Expr.Return (Expr.RawLength (Expr.Local "v")))) in
  analyze_with raw 1 = Some (ScalarSort,WithCode [ReadLocal 0] [ReadLocal 0;MeasureLength]) ∧
  object_with raw 1 = None.
Proof. done. Qed.

Section Trace.
  Context {W : Type}.
  Variable api : expression_runtime W nat.
  Variable x f : nat.
  Local Notation table := (Pools [] read_names).
  Local Notation args := [x;f].
  Local Notation start form := (acquire_expression api (timed_source form) args).

  Lemma direct_header w : effect_at (start DirectHeader) w (Returned x) w.
  Proof.
    intros out u. unfold acquire_expression,object_expression.
    cbn [timed_source header_expression manager_operand evaluate_return evaluate].
    rewrite (observe_success Possible (ObjectValue x)).
    destruct out; naive_solver.
  Qed.

  Lemma field_header w out u :
    start FieldHeader w out u <-> lookup_field api x 6 w out u.
  Proof.
    unfold acquire_expression,object_expression.
    rewrite (@evaluate_field string String.string_dec W nat api table
      (body_locals (suite (timed_source FieldHeader)) args) "x" x eq_refl 0 6 read_key _ _ _ eq_refl).
    split.
    - intros ([v|e] & next & Hstep & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out,u. split; first done. by destruct out.
  Qed.

  Lemma shadowed_suite form v w out u :
    suite_expression api (timed_source form) args v w out u <-> call_object api f [v] w out u.
  Proof.
    unfold suite_expression,object_expression.
    rewrite (@evaluate_local_call string String.string_dec W nat api table
      (with_locals (timed_source form) args v) "body" "x" f v eq_refl eq_refl).
    split.
    - intros ([a|e] & next & Hstep & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out,u. split; first done. by destruct out.
  Qed.
End Trace.
