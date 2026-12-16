From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace Attributes
  ContextManager ExceptionStack Interop.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary ExpressionFrame FrameTrace FrameExpression FrameOperations FrameArguments
  FrameResults FrameChecked FrameBody SavedGlobalModel GetterHeap ManagerHeap ManagerMethod.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable c : manager_case.
  Variable t : ExceptionStack.handler_stack nat.
  Definition manager_extra := frame_facts γ manager_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation source := (source_ready (managed_api c t) γ manager_heap manager_extra).

  (* Class entry 5 is gone when the getter returns. It need not
     remain reachable through any heap edge to survive the body. *)
  Lemma entry_support_with (api : expression_runtime access_state nat) answer held w :
    effect_at (lookup_field api 2 6) w answer Replaced ->
    Forall (live (manager_heap Replaced)) (result_roots (tagged_exit ObjectValue answer)) ->
    ⊢ supports_expression γ manager_heap (private_roots manager_extra) held w
      (attribute_effect api (ObjectValue 2) (ObjectValue 6)).
  Proof.
    intros Hentry Hlive.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ Hentry)).
    - done.
    - iIntros (rs) "Hs $".
      have Htable : object_at (manager_heap w) 1 (manager_class w) by done.
      have Hnew : live (manager_heap w) 14 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ (method_name ExitMethod) _ Htable Hnew
        with "Hs") as "Hs". by rewrite manager_edit.
  Qed.

  Lemma entry_ready_with (api : expression_runtime access_state nat) answer w :
    effect_at (lookup_field api 2 6) w answer Replaced ->
    Forall (live (manager_heap Replaced)) (result_roots (tagged_exit ObjectValue answer)) ->
    source_ready api γ manager_heap manager_extra (manager_bodies GetValue) [] w.
  Proof.
    intros Hentry Hlive.
    split; first by eexists; reflexivity. split.
    - apply check_roots_exact. by destruct w; vm_compute.
    - cbn [manager_bodies body_statement]. apply open_attribute.
      eapply open_constant with (x := 2); first done.
      eapply open_literal with (x := 6) (key := read_key); first done.
      eapply open_determined; [by eapply entry_support_with|exact (lift_value_at ObjectValue _ _ _ _
        Hentry)|].
      destruct answer as [a|e]; last done. by exists a.
  Qed.

  Lemma entry_support held w :
    ⊢ supports_expression γ manager_heap (private_roots manager_extra) held w
      (attribute_effect (managed_api c t) (ObjectValue 2) (ObjectValue 6)).
  Proof.
    apply (entry_support_with (managed_api c t) _ _ w (entry_effect w)).
    apply check_roots_exact. by destruct w as [[]|]; vm_compute.
  Qed.

  Lemma entry_ready w : source (manager_bodies GetValue) [] w.
  Proof.
    apply (entry_ready_with (managed_api c t) _ w (entry_effect w)).
    apply check_roots_exact. by destruct w as [[]|]; vm_compute.
  Qed.

  Theorem manager_ready key f xs w :
    manager_dispatch c f xs w = PythonFrame key ->
    stack_frame_ready (managed_api c t) manager_bodies (manager_calls_at c t) γ
      manager_heap manager_extra key f xs w.
  Proof.
    intros Hselect. apply manager_python in Hselect. apply source_on_stack.
    destruct key; destruct Hselect as [-> Hargs].
    - subst xs. apply entry_ready.
    - apply check_frame_sound; first by rewrite Hargs.
      apply check_roots_exact. by destruct w; vm_compute.
  Qed.
End Typing.
