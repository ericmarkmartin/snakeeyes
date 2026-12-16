From Stdlib Require Import String.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEffects
  ExpressionOwnership ExpressionBoundary FrameSteps FrameBody FrameExpression FrameOperations
  FrameArguments FrameResults FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalProgram
  LateLookup LateDispatch.

Local Open Scope string_scope.

Definition lookup_heap (w : lookup_world) := binding_heap w.1.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable allowed mutable : bool.
  Definition lookup_extra := frame_facts γ lookup_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation policy := (private_roots lookup_extra).
  Local Notation calls := (late_calls allowed mutable).
  Local Notation api := (replace_calls (logged_api allowed) (call calls)).
  Local Notation source := (source_ready api γ lookup_heap lookup_extra).

  Lemma counted_read_support held phase n :
    ⊢ supports_expression γ lookup_heap policy held (phase,n)
      (global_effect api (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (logged_at allowed phase n))).
    - destruct allowed; constructor; try done.
      + apply binding_live_target.
      + by exists (global_plain []).
    - by iIntros (rs) "$ $".
  Qed.

  Lemma logged_switch_support held phase n :
    ⊢ supports_expression γ lookup_heap policy held (phase,n)
      (attribute_effect api (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (logged_trigger phase n))).
    - destruct phase; constructor; try done; [by exists global_receiver|
        by exists (global_plain [])|by exists global_receiver].
    - iIntros (rs) "Hs $".
      have Htable : object_at (binding_heap phase) 11 (global_namespace phase) by done.
      have Hecho : live (binding_heap phase) 8 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hecho with "Hs") as "Hs".
      by rewrite binding_change.
  Qed.

  Lemma logged_switch_ready phase n : source (logged_bodies SwitchLogged) [2] (phase,n).
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [15]).
      exact (code_table_live _ _ _ _ _ (binding_closed phase) (proj2 (binding_tables phase))).
    - cbn [logged_bodies global_bodies body_statement]. apply open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined; [apply logged_switch_support|exact (lift_value_at ObjectValue
        _ _ _ _ (logged_trigger phase n))|].
      destruct phase; [by exists 2|done|by exists 2].
  Qed.

  Lemma counted_caller_ready phase n : source (logged_bodies RunLogged) logged_args (phase,n).
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      exact (code_table_live _ _ _ _ _ (binding_closed phase) (proj1 (binding_tables phase))).
    - apply open_call. eapply open_global with (x := 12) (key := target_key); first done.
      eapply open_determined; [apply counted_read_support|exact (lift_value_at ObjectValue
        _ _ _ _ (logged_at allowed phase n))|].
      destruct allowed; last done.
      apply open_argument, open_call. eapply open_local with (v := ObjectValue 3); first done.
      apply open_argument. eapply open_local with (v := ObjectValue 2); first done.
      apply open_no_args. apply (invoke_objects _ _ [2]); last done.
      intros y after _. apply open_no_args. apply (invoke_objects _ _ [y]); last done.
      intros result final _. by exists result.
  Qed.

  Theorem late_ready key f xs w :
    late_select mutable f xs w = PythonFrame key ->
    stack_frame_ready api logged_bodies calls γ lookup_heap lookup_extra key f xs w.
  Proof.
    intros Hdispatch. apply late_python in Hdispatch. apply source_on_stack.
    destruct w as [phase n], key; last done.
    - destruct Hdispatch as [-> ->]. apply counted_caller_ready.
    - destruct Hdispatch as [-> ->]. apply logged_switch_ready.
  Qed.
End Typing.
