From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionBoundary
  ExpressionLength ExpressionFrame FrameExpression FrameOperations FrameArguments FrameResults
  FrameMeasure FrameBuiltin FrameBody LengthSpecialize SavedGlobalModel SavedGlobalProgram
  BoxedModel BoxedHeap BoxedProgram BoxedSupport.

Local Open Scope string_scope.

Section Typing.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable opt : bool.
  Variable mode : length_mode.
  Local Notation api := (effective_boxed opt mode).
  Local Notation extra := (integer_extra γ).
  Local Notation source := (source_ready api γ integer_heap extra).
  Local Notation caller := (boxed_bodies (LengthCaller None)).
  Local Notation locals := (body_locals caller length_args).
  Local Notation checked := (open_expression api target_table locals γ
    integer_heap (private_roots extra)).

  (* Common argument proof for both callers. The dynamic caller
     additionally retains the selected callable underneath switch(x).
     No reasoning about the return value or the new world is needed. *)
  Lemma open_switch_argument stack w k :
    (∀ y after, call_object api 3 [2] w (Returned y) after -> k (ObjectValue y) after) ->
    checked switch_call stack w k (λ _ _, True).
  Proof.
    intros Hnext. apply open_call. eapply open_local with (v := ObjectValue 3); first done.
    apply open_argument. eapply open_local with (v := ObjectValue 2); first done.
    apply open_no_args. by apply (invoke_objects _ _ [2]).
  Qed.

  Lemma boxed_switch_ready w : source (boxed_bodies LengthSwitch) [2] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [15]).
      exact (code_table_live _ _ _ _ _ (integer_closed w) (proj2 (integer_tables w))).
    - cbn [boxed_bodies global_bodies body_statement]. apply open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined; [apply length_switch_support|exact (lift_value_at ObjectValue
        _ _ _ _ (trigger_at w))|].
      destruct w; [by exists 2|done|by exists 2].
  Qed.

  Lemma dynamic_ready w : source caller length_args w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      exact (code_table_live _ _ _ _ _ (integer_closed w) (proj1 (integer_tables w))).
    - apply open_call. eapply open_global with (x := 12) (key := target_key); first done.
      eapply open_determined; [apply length_target_support|exact (lift_value_at ObjectValue
        _ _ _ _ (target_at w))|].
      apply open_argument, open_switch_argument. intros y after _.
      apply open_no_args. apply (invoke_objects _ _ [y]); last done.
      intros result final _. by exists result.
  Qed.

  Lemma inlined_ready w : source (boxed_bodies (LengthCaller (Some 5))) length_args w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      exact (code_table_live _ _ _ _ _ (integer_closed w) (proj1 (integer_tables w))).
    - apply (open_boxed_length api _ _ _ _ _ (length_scalar γ opt mode) cached_ints
        eq_refl (length_cache γ opt mode)).
      apply open_switch_argument. intros y after _. exists y. split; first done.
      split; last done. intros result final _. by exists result.
  Qed.

  Theorem boxed_ready key f xs w :
    boxed_dispatch opt f xs w = PythonFrame key ->
    stack_frame_ready api boxed_bodies (boxed_calls opt mode) γ integer_heap extra key f xs w.
  Proof.
    intros Hdispatch. apply boxed_python in Hdispatch. apply source_on_stack.
    destruct key; destruct Hdispatch as [-> Hargs].
    - destruct Hargs as [-> ->]. have Hd := dynamic_ready w. have Hi := inlined_ready w.
      destruct opt, w; first [exact Hd|exact Hi].
    - subst xs. apply boxed_switch_ready.
    - destruct xs as [|x [|y xs]]; try done.
      apply (boxed_length_ready api cached_ints); [done|apply length_scalar|
        apply length_cache|by exists (global_plain [])].
  Qed.
End Typing.
