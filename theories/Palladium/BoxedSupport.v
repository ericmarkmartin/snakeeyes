From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes Length Boxing.
From SnakeEyes.Iris Require Import Ownership RootList MethodGraph.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary FrameTrace FrameBoxing GraphBoxing SavedGlobalModel BoxedModel BoxedHeap
  BoxedProgram.

Section Support.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Variable opt : bool.
  Variable mode : length_mode.
  Definition integer_extra := frame_facts γ integer_heap (λ _ _, list_roots γ integer_reserve).
  Local Notation policy := (private_roots integer_extra).
  Local Notation api := (effective_boxed opt mode).

  Lemma length_target_support held w :
    ⊢ supports_expression γ integer_heap policy held w
      (global_effect api (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (target_at w))).
    - constructor; [apply integer_live_target|done].
    - by iIntros (rs) "$ $".
  Qed.

  Lemma length_switch_support held w :
    ⊢ supports_expression γ integer_heap policy held w
      (attribute_effect api (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (trigger_at w))).
    - destruct w; constructor; try done; [by exists global_receiver|
        by exists (global_plain [])|by exists global_receiver].
    - iIntros (rs) "Hs $".
      have Htable : object_at (integer_heap w) 11 (global_namespace w) by done.
      have Hecho : live (integer_heap w) 8 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hecho with "Hs") as "Hs".
      by rewrite integer_change.
  Qed.

  Context `{!ghost_varG Σ (machine_state binding_state nat)}.

  Lemma length_scalar : scalar_contract γ integer_heap integer_extra api.
  Proof.
    apply graph_scalar.
    - intros x w. by exists (measure_result mode x w), w.
    - intros x w r after [-> ->]. split; first done.
      destruct x as [|[|[|x]]]; try by exists (global_plain []).
      destruct w, mode; try done. by exists (global_plain []).
    - by iIntros (x w r after [_ ->]) "$".
  Qed.

  Lemma length_cache : constructor_contract γ integer_heap integer_extra api cached_ints.
  Proof.
    apply graph_constructor.
    - intros n w. exists (constructed n), w. by apply cached_at.
    - intros n w r after Hr. apply cached_at in Hr as [-> ->]. split; first done.
      unfold constructed. destruct (Z.eqb _ _); by exists (global_plain []).
    - iIntros (n w r after Hr). apply cached_at in Hr as [_ ->]. by iIntros "$".
  Qed.
End Support.
