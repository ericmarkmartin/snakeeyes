From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes CodeNames CheckGraph
  Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionBoundary ExpressionFrame FrameTrace SortServices SortOperations
  Flow FlowTyping FlowOperands FlowBody SavedGlobalModel
  GetterHeap GetterModel GetterProgram.

Section Typed.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition access_extra := frame_facts γ access_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation roots := (private_roots access_extra).

  (* Even the exceptional path updates the owner class, while the
     descriptor and all other suspended temporaries remain rooted. *)
  Lemma access_target_support held w :
    ⊢ supports_expression γ access_heap roots held w
      (global_effect access_effective (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (access_target_at w))).
    - destruct w as [[|]|]; constructor; try done; by exists (global_plain []).
    - iIntros (rs) "Hs $".
      have Hclass : object_at (access_heap w) 1 (owner_record w) by done.
      have Hnext : live (access_heap w) 11 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ read_key _ Hclass Hnext with "Hs") as "Hs".
      by rewrite access_update.
  Qed.

  Lemma access_operations key inputs w :
    route_services access_effective no_bits (Flow.table (access_bodies key)) γ
      access_heap roots SharedCalls (access_code key) inputs w.
  Proof.
    destruct key; try by apply call_only_services; repeat split.
    cbn [access_code route_services].
    eapply services_name with (x:=12); first done.
    split; [intros _; apply access_target_support|intros; by apply no_services].
  Qed.

  Theorem access_ready key f xs w :
    access_dispatch f xs w = PythonFrame (inl key) ->
    flow_ready (Σ:=Σ) access_api no_bits access_bodies access_host
      access_dispatch access_native key γ access_heap access_extra xs w.
  Proof.
    intros H%access_arity_required. exists (access_code key). split.
    - rewrite H. apply checked_access.
    - split; last apply access_operations. apply check_roots_exact. by destruct key.
  Qed.
End Typed.
