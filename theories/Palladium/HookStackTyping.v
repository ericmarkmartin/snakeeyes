From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes AttributeHook CheckGraph
  Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership Tracing MethodGraph Size.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionBoundary ExpressionFrame FrameTrace SortServices SortOperations
  Flow FlowTyping FlowOperands FlowBody RetryBinding RetryGraph SavedGlobalModel
  GetterHeap GetterModel GetterProgram HookStackGraph HookStackModel HookStackProgram
  HookStackOutcome.

Section Graph.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition hook_extra := frame_facts γ hooked_heap (λ _ _, (emp%I : iProp Σ)).
  Local Notation roots := (private_roots hook_extra).

  (* Two ordinary class writes. Both the descriptor and the old
     fallback can lose their last incoming edge during these writes.
     All held roots, including suspended frames, stay intact. *)
  Lemma traced_owner w u rs :
    tracing_state γ (hooked_heap w) rs ==∗ tracing_state γ (hooked_heap u) rs.
  Proof.
    iIntros "Hs".
    pose previous := hook_record_at (current_field w.1) (saved_hook w).
    pose changed := put_attribute previous read_key (current_field u.1).
    set h := <[1 := Some changed]> (hooked_heap w).
    have Hclass : object_at (hooked_heap w) 1 previous by done.
    have Hnext : live (hooked_heap w) (current_field u.1).
    { destruct u as [[b|] n]; [by exists active_descriptor|by exists (global_plain [])]. }
    have Hnew : object_at h 1 changed by done.
    have Hsaved : live h (saved_hook u).
    { destruct u as [[b|] [|k]]; [by exists (global_plain [28])|..]; by exists (global_plain [30]). }
    iMod (traced_put_attribute _ _ _ _ _ read_key _ Hclass Hnext with "Hs") as "Hs".
    iMod (traced_put_attribute _ _ _ _ _ getattr_name _ Hnew Hsaved with "Hs") as "Hs".
    by rewrite /h insert_insert_eq /changed /previous /hooked_heap update_owner.
  Qed.

  Lemma hook_release :
    ⊢ supports_release clear_hook (graph_runtime hooked_heap γ id hook_extra).
  Proof.
    apply release_pending; first by intros e w; exists (after_hook_clear w).
    intros e w u rs _. iIntros "Hs [Hfacts $]".
    iMod (traced_owner w u rs with "[Hs Hfacts]") as "[$ $]"; by iFrame.
  Qed.

  Variable accept : bool.
  Local Notation effective := (hooked_effective accept).
  Local Notation host := (hooked_host accept).

  Lemma hook_target_support held w :
    ⊢ supports_expression γ hooked_heap roots held w
      (global_effect effective (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (hook_target_at w))).
    - destruct w as [[[|]|] k]; constructor; try done; by exists (global_plain []).
    - iIntros (rs) "Hs $". by iApply traced_owner.
  Qed.

  Lemma hook_operations key inputs w :
    route_services effective no_bits (Flow.table (access_bodies key)) γ
      hooked_heap roots SharedCalls (access_code key) inputs w.
  Proof.
    destruct key; try by apply call_only_services; repeat split.
    cbn [access_code route_services].
    eapply services_name with (x:=12); first done.
    split; [intros _; apply hook_target_support|intros; by apply no_services].
  Qed.

  Theorem hook_ready key f xs w :
    hook_dispatch f xs w = PythonFrame (inl key) ->
    flow_ready (Σ:=Σ) hooked_api no_bits access_bodies host
      hook_dispatch hooked_native key γ hooked_heap hook_extra xs w.
  Proof.
    intros H%hook_shape. exists (access_code key). split.
    - rewrite H. apply checked_access.
    - split; last apply hook_operations. apply check_roots_exact. by destruct key.
  Qed.

  Theorem backup_ready old f xs w :
    hook_dispatch f xs w = PythonFrame (inr (inl old)) ->
    flow_ready (Σ:=Σ) hooked_api no_bits backup_body host
      hook_dispatch hooked_native old γ hooked_heap hook_extra xs w.
  Proof.
    intros H%backup_shape. exists (backup_code old). split.
    - rewrite H. apply checked_backup.
    - split; first by apply check_roots_exact; destruct old.
      apply call_only_services. by destruct old; repeat split.
  Qed.
End Graph.
