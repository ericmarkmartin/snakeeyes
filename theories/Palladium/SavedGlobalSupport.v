From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary FrameTrace SavedGlobalModel SavedGlobalGraph SavedGlobalProgram.

Section Support.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition global_extra := frame_facts γ binding_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation policy := (private_roots global_extra).

  Lemma target_support held w :
    ⊢ supports_expression γ binding_heap policy held w
      (global_effect effective_binding (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (target_at w))).
    - constructor; [apply binding_live_target|done].
    - by iIntros (rs) "$ $".
  Qed.

  (* While the switch frame runs, caller temporaries remain among
     the unmodified external roots. Replacing the global field does
     not consume the captured callee, even on the exceptional path. *)
  Lemma switch_support held w :
    ⊢ supports_expression γ binding_heap policy held w
      (attribute_effect effective_binding (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (trigger_at w))).
    - destruct w; constructor; try done; [by exists global_receiver|
        by exists (global_plain [])|by exists global_receiver].
    - iIntros (rs) "Hs $".
      have Htable : object_at (binding_heap w) 11 (global_namespace w) by done.
      have Hecho : live (binding_heap w) 8 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hecho with "Hs") as "Hs".
      by rewrite binding_change.
  Qed.
End Support.
