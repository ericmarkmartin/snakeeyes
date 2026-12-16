From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionFrame
  ExpressionEffects ExpressionExact FrameExact ReturnInvoke SavedGlobalModel
  KeywordPack KeywordDynamic KeywordNativeRuns KeywordExpression DefaultModel DefaultProgram.

Local Open Scope string_scope.
Local Notation invoke := (call default_calls).
Local Notation initial phase := ((false,phase) : default_world).
Local Notation changed phase := ((true,phase) : default_world).

Definition final_default (phase : option bool) : default_world :=
  match phase with Some false => changed phase | _ => initial phase end.
Definition output_default (phase : option bool) : api_result nat nat :=
  match phase with None => Returned 12 | _ => Raised 7 end.
Definition choice_result (phase : option bool) x : api_result nat nat :=
  match phase with Some true => Raised 7 | _ => Returned x end.

Lemma echo_default x w :
  effect_at (invoke 5 [x]) w (Returned x) w.
Proof.
  apply (exact_python default_dispatch default_api default_bodies default_adapter DefaultEcho);
    [done|by eexists; reflexivity|].
  apply exact_local. done.
Qed.

(* The incoming local retains x even though evaluating the callee
   replaces the defaults tuple again. Returning x through Python's
   identity frame preserves that exact object, including aliases. *)
Lemma choose_default phase x :
  effect_at (invoke 3 [2;x]) (changed phase) (choice_result phase x) (initial phase).
Proof.
  pose locals := body_locals (default_bodies DefaultSelect) [2;x].
  have Hget : expression_at actual_defaults choose_table locals read_in_body (changed phase)
      (tagged_exit ObjectValue (getter_reply (changed phase))) (initial phase).
  { eapply exact_get with (x := 2) (name := 13).
    - apply exact_local. done.
    - apply (exact_literal _ _ _ _ _ trigger_key). done.
    - apply change_defaults. }
  apply (exact_python default_dispatch default_api default_bodies default_adapter DefaultSelect);
    [done|by eexists; reflexivity|].
  destruct phase as [[|]|]; first by apply callee_error.
  all: eapply exact_call with (f := 5) (xs := [x]); first exact Hget.
  all: try (eapply exact_cons; [apply exact_local; reflexivity|apply exact_no_args]).
  all: apply echo_default.
Qed.

Lemma selected_default_call w x r u :
  selected_defaults 3 (default_values x) w r u <->
    invoke 3 [x;current_default w] w r u.
Proof.
  unfold selected_defaults, fixed_keywords.
  rewrite (known_frame _ _ _ _ _ _ _ _ _ _ _ _ (default_selected w x) (default_assignment w x)).
  split; [by intros (mid & H & ->)|by exists u].
Qed.

Lemma supplied_default phase :
  effect_at (selected_defaults 3 (default_values 2))
    (changed phase) (choice_result phase 12) (initial phase).
Proof. intros r u. rewrite selected_default_call. apply choose_default. Qed.

(* An ordinary expression proof applies the checked lowering theorem,
   keeping argument evaluation and signature lookup in distinct worlds. *)
Lemma call_with_keyword phase :
  expression_at actual_defaults site_pool (body_locals (default_bodies DefaultMain) [3])
    caller_expression (initial phase) (tagged_exit ObjectValue (output_default phase))
    (final_default phase).
Proof.
  pose locals := body_locals (default_bodies DefaultMain) [3].
  have Hf : expression_at actual_defaults site_pool locals (Expr.Local "choose")
      (initial phase) (Returned (ObjectValue 3)) (initial phase) by apply exact_local.
  have Hget : expression_at actual_defaults site_pool locals read_before_call (initial phase)
      (tagged_exit ObjectValue (getter_reply (initial phase))) (changed phase).
  { eapply exact_get with (x := 2) (name := 13).
    - apply exact_constant. done.
    - apply exact_constant. done.
    - apply change_defaults. }
  intros mode post fail.
  rewrite (emit_keywords_correct actual_defaults site_pool locals selected_defaults
    mode 8 0 call_site target_names _ _ _ eq_refl eq_refl registered_site).
  unfold evaluate_keywords. cbn [call_site invoked supplied labelled fmap list_fmap evaluate_all].
  unfold followed. rewrite Hf /dispatch_exit Hget.
  have Hrun := observe_at mode _ _ _ _ post fail
    (lift_value_at ObjectValue _ _ _ _ (supplied_default phase)).
  destruct phase as [[|]|]; [exact Hrun|done|exact Hrun].
Qed.

Theorem default_outcome phase :
  effect_at (invoke 10 [3]) (initial phase) (output_default phase) (final_default phase).
Proof.
  apply (exact_python default_dispatch default_api default_bodies default_adapter DefaultMain);
    [done|by eexists; reflexivity|]. apply call_with_keyword.
Qed.
