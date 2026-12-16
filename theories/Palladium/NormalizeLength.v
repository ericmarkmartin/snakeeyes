From Stdlib Require Import String ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Attributes Boxing.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionMachine ExpressionEffects ExpressionExact FrameExact OperandSort
  Block BlockCheck BlockRefinement ScalarClosure ScalarObservation
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedScalar
  Normalize NormalizeEval NormalizeScalar.

Local Open Scope string_scope.

(* Internal scalar method. Looking up the descriptor may mutate the
   namespace and returns the receiver itself or raises. The following
   measurement uses graph_length, a lower-level service independent
   of this new slot. No integer constructor is installed here. *)
Definition field_measure :=
  Expr.RawLength (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)).
Definition field_body := Body 4 ["x"] trigger_table (Expr.Return field_measure).
Definition field_api mode := scalar_api mode (λ _, impossible_effect).
Definition field_lookup (_ : binding_state) x :=
  if Nat.eqb x 2 then Some tt else None.
Definition field_missing (_ : nat) (w : binding_state) (e : nat) t := e = 18 ∧ t = w.
Definition field_reply mode w : api_result (length_value 1000) nat :=
  match switch_answer w with
  | Returned y => measure_result mode y EchoInstalled
  | Raised e => Raised e
  end.
Definition field_number (out : api_result (length_value 1000) nat) : api_result Z nat :=
  match out with Returned n => Returned (length_Z n) | Raised e => Raised e end.
Definition field_handler mode (_ : unit) (_ : nat) w
    (out : api_result (length_value 1000) nat) t :=
  field_number out = field_number (field_reply mode w) ∧ t = EchoInstalled.

Lemma field_number_iff r t :
  field_number r = field_number t <-> scalar_exit r = scalar_exit t.
Proof. destruct r,t; cbn; split; congruence. Qed.

Definition generated_handler mode (_ : unit) :=
  scalar_method (field_api mode) 1000 (normalized_slot field_body []).
Definition generated_size mode :=
  length_call 1000 field_lookup field_missing (generated_handler mode).
Definition field_program :=
  SaveCode [ReadLocal 0]
   (SaveCode [LoadNameLiteral 0]
    (SaveCode [ReadLocal 1; ReadLocal 0; LookupAttribute]
     (SaveCode [ReadLocal 0; MeasureLength] (ReturnCode [ReadLocal 0])))).

Example generated_length_checked :
  analyze_block (normalize_body field_body) 1 = Some (ScalarSort,field_program) ∧
  object_block (normalize_body field_body) 1 = None.
Proof. by split. Qed.

Section Measure.
  Variable mode : length_mode.
  Local Notation api := (field_api mode).
  Local Notation locals := [("x",ObjectValue 2)].

  Lemma field_read w :
    expression_at api trigger_table locals field_measure w
      (scalar_exit (field_reply mode w)) EchoInstalled.
  Proof.
    have Hget : expression_at api trigger_table locals
      (Expr.GetAttr (Expr.Local "x") (Expr.NameLiteral 0)) w
      (tagged_exit ObjectValue (switch_answer w)) EchoInstalled.
    { eapply exact_get with (x:=2) (name:=13); first by apply exact_local.
      - by apply (exact_literal _ _ _ _ _ trigger_key).
      - apply trigger_at. }
    unfold field_reply. destruct (switch_answer w) as [x|e].
    - eapply exact_measure; [exact Hget|by intros].
    - by apply operand_error.
  Qed.

  Lemma field_at w :
    effect_at (block_operation api (Block [] field_body) [2]) w
      (scalar_exit (field_reply mode w)) EchoInstalled.
  Proof.
    intros out after.
    change (evaluate_return api trigger_table locals Possible (Expr.Return field_measure) w
      (λ v t, v = out ∧ t = after) <->
      out = scalar_exit (field_reply mode w) ∧ after = EchoInstalled).
    rewrite (exact_return _ _ _ _ _ _ _ _ _ (field_read w)). naive_solver.
  Qed.

  Lemma field_fits w : length_format 1000 (scalar_exit (field_reply mode w)).
  Proof. apply length_representation. by eexists. Qed.

  Lemma generated_size_at w :
    effect_at (observed_scalar (generated_size mode 2)) w
      (scalar_exit (field_reply mode w)) EchoInstalled.
  Proof.
    eapply selected_observed with (s:=tt); first done.
    apply scalar_body_observed; [by eexists; reflexivity|apply field_fits|].
    intros out t. rewrite /block_operation normalized_source. exact (field_at w out t).
  Qed.

  Theorem generated_encoding w z err t :
    size_call 1000 field_lookup field_missing (generated_handler mode) 2 w z err t <->
    t = EchoInstalled ∧
      match field_reply mode w with
      | Returned n => z = length_Z n ∧ err = None
      | Raised e => z = (-1)%Z ∧ err = Some e
      end.
  Proof.
    rewrite (encode_observed _ _ _ _ _ _ _ _ _ _ _ (generated_size_at w)).
    by destruct (field_reply mode w).
  Qed.
End Measure.
