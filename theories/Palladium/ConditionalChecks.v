From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Condition.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionSequence ExpressionEffects ExpressionExact
  Flow FlowCheck OperandSort Conditional ConditionalPlan ConditionalOperands.

Section Shape.
  Local Definition x := Conditional.Strict (Expr.Local 0).
  Local Definition slot := Pools [3] [].
  Local Notation body := (generate_routine 0 9 [0] slot).

  (* Python object returns and internal scalar returns use the same
     syntax. Only the former may be registered as ordinary frames. *)
  Example scalar_arm :
    ∃ p, analyze_flow (body (guarded_length 0)) 1 = Some (ScalarSort,p).
  Proof. by eexists. Qed.
  Example scalar_boundary : object_flow (body (guarded_length 0)) 1 = None.
  Proof. done. Qed.
  Example boxed_arm :
    is_Some (object_flow (body (Conditional.BoxInteger (guarded_length 0))) 1).
  Proof. by eexists. Qed.

  Example scalar_test_needs_box :
    analyze_flow (body (Conditional.IfElse (Conditional.RawLength x) x x)) 1 = None.
  Proof. done. Qed.
  Example check_skipped_names :
    analyze_flow (body (Conditional.Or x (Conditional.Strict (Expr.Local 1)))) 1 = None.
  Proof. done. Qed.
  Example check_truth_slot :
    object_flow (generate_routine 1 9 [0] slot (Conditional.And x x)) 1 = None.
  Proof. done. Qed.
End Shape.

(* If one possible test outcome would block the measurement, the
   completed relation can still be nonempty. This is why the required
   direction of local_guarded_length checks progress after true. *)
Local Definition missing_size : expression_runtime unit nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 10 (λ _, impossible_effect) (λ _, impossible_effect).
Local Definition either_bit (_ : nat) : effect unit bool nat :=
  λ w r u, ∃ b, r = Returned b ∧ u = w.

Example completed_false_branch :
  observe_effect Required (guarded either_bit (raw_length missing_size) 2) tt
    (λ _ _, True) (λ _ _, True).
Proof.
  split.
  - exists (Returned 0%Z),tt. apply guarded_exact. exists (Returned false),tt.
    split; [by exists false|done].
  - by intros [].
Qed.

Example true_branch_stuck :
  ¬ return_term missing_size either_bit (Pools [] []) [(0,ObjectValue 2)] Required
    (guarded_length 0) tt (λ _ _, True).
Proof.
  unfold return_term, guarded_length. cbn [evaluate_term]. unfold followed.
  have Hx : expression_at missing_size (Pools [] []) [(0,ObjectValue 2)]
      (Expr.Local 0) tt (Returned (ObjectValue 2)) tt by apply exact_local.
  rewrite Hx /dispatch_exit. intros [_ H].
  specialize (H (Returned true) tt ltac:(by exists true)).
  cbn [dispatch_exit] in H. rewrite Hx /dispatch_exit in H.
  cbn [measure_effect raw_length missing_size] in H.
  by rewrite observe_lift observe_impossible in H.
Qed.
