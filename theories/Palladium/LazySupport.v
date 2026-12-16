From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary FrameTrace SavedGlobalModel SavedGlobalGraph LazyGraph LazyService.

Section Protocol.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition lazy_extra := frame_facts γ lazy_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation roots := (private_roots lazy_extra).
  Variable take bit : bool.
  Local Notation api := (lazy_api take bit).

  Lemma lazy_target_support held w :
    ⊢ supports_expression γ lazy_heap roots held w (global_effect api (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (target_at w))).
    - constructor; last done. do 4 apply live_insert. apply binding_live_target.
    - by iIntros (rs) "$ $".
  Qed.

  (* The captured outer target may be the only remaining reference to
     picker 5. Preserve every caller root while replacing the global
     edge and transfer the result or exception to the current frame. *)
  Lemma lazy_switch_support held w :
    ⊢ supports_expression γ lazy_heap roots held w
      (attribute_effect api (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (trigger_at w))).
    - destruct w; constructor; try done; [by exists global_receiver|
        by exists (global_plain [])|by exists global_receiver].
    - iIntros (rs) "Hs $".
      have Htable : object_at (lazy_heap w) 11 (global_namespace w) by done.
      have Hecho : live (lazy_heap w) 8 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ target_key _ Htable Hecho with "Hs") as "Hs".
      by rewrite lazy_update.
  Qed.
End Protocol.
