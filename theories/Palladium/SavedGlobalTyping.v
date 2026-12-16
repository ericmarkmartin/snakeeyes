From Stdlib Require Import String.
From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionBoundary
  ExpressionFrame FrameExpression FrameOperations FrameArguments FrameResults FrameChecked
  FrameBody SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport.

Local Open Scope string_scope.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation extra := (global_extra γ).
  Local Notation source := (source_ready effective_binding γ binding_heap extra).
  Local Notation outer_locals := (body_locals (global_bodies Outer) outer_args).
  Local Notation check := (open_expression effective_binding target_table outer_locals γ
    binding_heap (private_roots extra)).

  Lemma open_target stack w k fail :
    k (ObjectValue (selected_target w)) w ->
    check (Expr.Global 0) stack w k fail.
  Proof.
    intros Hnext. eapply open_global with (x := 12) (key := target_key); first done.
    eapply open_determined; [apply target_support|exact (lift_value_at ObjectValue _ _ _ _
      (target_at w))|done].
  Qed.

  Lemma checked_switch w : source (global_bodies Switch) [2] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [15]).
      exact (code_table_live _ _ _ _ _ (binding_closed w) (proj2 (binding_tables w))).
    - cbn [global_bodies body_statement]. apply open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined; [apply switch_support|exact (lift_value_at ObjectValue _ _ _ _
        (trigger_at w))|].
      destruct w; [by exists 2|done|by exists 2].
  Qed.

  (* The first target and x stay below both argument calls. No lemma
     about the result of either nested call is needed for safety.
     Resolve the second occurrence in the world returned by switch. *)
  Lemma checked_outer w : source (global_bodies Outer) outer_args w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      exact (code_table_live _ _ _ _ _ (binding_closed w) (proj1 (binding_tables w))).
    - cbn [global_bodies body_statement]. apply open_call, open_target.
      apply open_argument. eapply open_local with (v := ObjectValue 2); first done.
      apply open_argument, open_call.
      eapply open_local with (v := ObjectValue 3); first done.
      apply open_argument. eapply open_local with (v := ObjectValue 2); first done.
      apply open_no_args. apply (invoke_objects _ _ [2]); last done.
      intros switched mid Hswitch. apply open_argument, open_call, open_target.
      apply open_argument. eapply open_local with (v := ObjectValue 12); first done.
      apply open_no_args. apply (invoke_objects _ _ [12]); last done.
      intros third after Hthird. apply open_argument.
      eapply open_local with (v := ObjectValue 2); first done.
      apply open_no_args. apply (invoke_objects _ _ [2;switched;third;2]); last done.
      intros result final _. by exists result.
  Qed.

  Theorem global_ready key f xs w :
    global_dispatch f xs w = PythonFrame key ->
    stack_frame_ready effective_binding global_bodies binding_calls γ binding_heap extra
      key f xs w.
  Proof.
    intros Hselect. apply global_python in Hselect. apply source_on_stack.
    destruct key; destruct Hselect as [-> Hargs].
    - subst xs. apply checked_outer.
    - subst xs. apply checked_switch.
    - apply check_frame_sound; first by rewrite Hargs.
      constructor; [by exists (global_plain [])|done].
  Qed.
End Typing.
