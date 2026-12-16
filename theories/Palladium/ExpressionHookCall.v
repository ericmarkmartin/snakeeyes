From Stdlib Require Import String ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace
  Lookup Methods HookOverride.
From SnakeEyes.Iris Require Import Ownership TracingUpdates HookOverride.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns ExpressionOwnership ExpressionTyping
  ExpressionSafety ExpressionGraph ExpressionHook ExpressionHookOwnership ExpressionHookSafety.

Local Open Scope string_scope.
Local Notation reserve := ({[+ 5 +]} ⊎ {[+ 7 +]} : gmultiset nat).

(* return f(obj.field, obj.field)
   The two syntactically identical arguments have different results.
   Reuse the same invocation relation as the underlying hook methods. *)
Definition reads_api (model : lookup_model hook_world nat unit) :=
  ExpressionRuntime (λ _, impossible_effect) (dynamic_attribute model (λ _, 7))
    (λ f args, expose_errors (λ _ : unit, 7) (call_function switching_methods f args))
    100%Z (λ _, impossible_effect) (λ _, impossible_effect).
Definition reads_locals f := [("obj",ObjectValue 2); ("f",ObjectValue f)].
Definition reads_expr := Expr.GetAttr (Expr.Local "obj") (Expr.NameLiteral 0).
Definition reads_statement :=
  Expr.Return (Expr.Call (Expr.Local "f") [reads_expr; reads_expr]).
Definition reads_code := [ReadLocal 1; ReadLocal 0; LoadNameLiteral 0; LookupAttribute;
  ReadLocal 0; LoadNameLiteral 0; LookupAttribute; InvokeObject 2].

Example compile_reads f :
  lower_return (frame_layout field_names (reads_locals f)) reads_statement = Some reads_code.
Proof. reflexivity. Qed.

Definition reads_final f := hook_invoke hook_second f [6;2].
Definition reads_post f := field_answer (hook_answer f) (reads_final f).

Lemma reads_live f : live (field_heap hook_second) (field_identity (hook_answer f)).
Proof.
  unfold hook_answer. repeat case_match; first [by exists hook_object|by exists hook_subject].
Qed.

Lemma reads_stage f : hook_stage (reads_final f) = hook_stage hook_second.
Proof. by destruct f as [|[|[|[|f]]]]. Qed.

Lemma reads_rooted f :
  live (field_heap hook_start) f ->
  rooted (field_heap hook_start)
    (reserve ⊎ list_to_set_disj (input_roots field_names (reads_locals f).*2)).
Proof.
  intros Hf. have Hsplit : reserve ⊎ list_to_set_disj [6;2;f] = hook_roots ⊎ {[+ f +]}.
  { rewrite /hook_roots !list_to_set_disj_cons list_to_set_disj_nil. multiset_solver. }
  change (rooted (field_heap hook_start) (reserve ⊎ list_to_set_disj [6;2;f])).
  rewrite Hsplit. intros x Hx. rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton in Hx.
  destruct Hx as [Hx| ->]; [by apply hook_rooted|done].
Qed.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable f : nat.
  Local Notation inputs := (reads_locals f).*2.
  Local Notation api := (reads_api switching_lookup).
  Local Notation args := [ObjectValue 2; ObjectValue 6; ObjectValue f].
  Local Notation policy := (field_policy (Σ := Σ) reserve).

  (* The result gets its own root before the call's three temporary
     arguments are released. That includes aliases of either field. *)
  Lemma type_reads_call γ :
    expression_typed api field_names inputs γ field_heap (policy γ) (reads_post f)
      args [InvokeObject 2] hook_second.
  Proof.
    have Ha : effect_at (instruction_effect api field_names inputs (InvokeObject 2) args)
        hook_second (field_result (hook_answer f)) (reads_final f).
    { change (effect_at (lift_value ObjectValue (call_object api f [6;2])) hook_second
        (field_result (hook_answer f)) (reads_final f)).
      apply lift_value_at, expose_errors_at. by intros. }
    eapply type_known; [|exact Ha|].
    - iApply (supports_traced _ _ _ _ _ _ _ _ _ (field_identity (hook_answer f)) Ha).
      { by destruct (hook_answer f). }
      iIntros "Hs Hg".
      iMod (traced_root _ _ _ _ (reads_live f) with "Hs") as "[Hs Hr]".
      iModIntro. rewrite /field_heap /old_descriptor reads_stage. by iFrame.
    - unfold reads_post, field_answer. destruct (hook_answer f); first constructor. all: by split.
  Qed.

  Lemma type_reads γ :
    f ≠ 4 ->
    expression_typed api field_names inputs γ field_heap (policy γ) (reads_post f)
      [] reads_code hook_start.
  Proof.
    intros Hf. eapply type_local with (v := ObjectValue f); first done.
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := field_key); first done.
    eapply type_field; [|apply field_initial_transition| | |]; first done.
    - rewrite gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver.
    - change (4 ∉ [f;6;2;f]). set_solver.
    - eapply type_local with (v := ObjectValue 2); first done.
      eapply type_name with (x := 6) (key := field_key); first done.
      eapply type_field; [|apply field_changed_transition| | |]; first done.
      + rewrite gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver.
      + change (4 ∉ [6;f;6;2;f]). set_solver.
      + apply type_reads_call.
  Qed.

  Lemma type_abandoned_reads γ :
    f ≠ 4 ->
    expression_typed (reads_api propagate_lookup) field_names inputs γ field_heap
      (policy γ) (field_answer (Raised tt) hook_failed) [] reads_code hook_start.
  Proof.
    intros Hf. eapply type_local with (v := ObjectValue f); first done.
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := field_key); first done.
    eapply type_field; [|apply field_error_transition| | |]; first done.
    - rewrite gmultiset_elem_of_disj_union !gmultiset_elem_of_singleton. naive_solver.
    - change (4 ∉ [f;6;2;f]). set_solver.
    - by split.
  Qed.
End Typing.

Theorem reads_safe f :
  live (field_heap hook_start) f -> f ≠ 4 ->
  field_safe (reads_api switching_lookup) (reads_locals f).*2 reads_code (reads_post f).
Proof.
  intros Hlive Hfree. eapply field_bootstrap; first by apply reads_rooted.
  intros γ. by apply type_reads.
Qed.

Theorem reads_source f :
  live (field_heap hook_start) f -> f ≠ 4 ->
  evaluate_return (reads_api switching_lookup) field_names (reads_locals f) Required
    reads_statement hook_start (λ r w,
      expression_exit field_names field_heap (reads_post f) (reads_locals f).*2 r (w,pending r)).
Proof.
  intros Hlive Hfree. apply (lower_return_safe _ _ _ _ _ (compile_reads f)).
  by apply reads_safe.
Qed.

Example returns_receiver_after_both_reads :
  field_safe (reads_api switching_lookup) (reads_locals 5).*2 reads_code
    (field_answer (Returned 2) (hook_invoke hook_second 5 [6;2])).
Proof. apply (reads_safe 5); [by exists hook_object|done]. Qed.

Example raises_after_both_reads :
  field_safe (reads_api switching_lookup) (reads_locals 3).*2 reads_code
    (field_answer (Raised tt) (hook_invoke hook_second 3 [6;2])).
Proof. apply (reads_safe 3); [by exists hook_object|done]. Qed.

Example failed_argument_skips_call :
  field_safe (reads_api propagate_lookup) (reads_locals 5).*2 reads_code
    (field_answer (Raised tt) hook_failed).
Proof.
  eapply field_bootstrap; first by apply reads_rooted; exists hook_object.
  intros γ. by apply type_abandoned_reads.
Qed.
