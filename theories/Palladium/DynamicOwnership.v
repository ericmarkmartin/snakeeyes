From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Lookup
  HookOverride RetainedHook Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionBoundary ExpressionFrame ExpressionHook ExpressionHookOwnership
  ExpressionRelayHook FrameTrace FrameBody StackProgram StackCallbacks StackCallbackGraph
  SortServices SortOperations SortTyping DynamicName DynamicLookup DynamicCalls.

Section Ownership.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation extra := (callback_resources γ).
  Local Notation second := (lift_value ObjectValue (lookup_field (name_full false) 2 6)).

  (* The post-call receiver is still live. The new method returns
     that very object, so the result needs another independent root.
     The old descriptor stays in the external owner's ledger. *)
  Lemma renamed_support held :
    ⊢ supports_expression γ field_heap (private_roots extra) held retained_success second.
  Proof.
    have Hread : effect_at second retained_success (Returned (ObjectValue 2))
        (retained_reread retained_success).
    { eapply lift_value_at with (out:=Returned 2).
      apply (dynamic_attribute_at _ (λ _,7) 2 6 retained_success (Returned 2)).
      exact (retained_second (hook_events retained_success)). }
    iApply (support_graph_operation γ field_heap (λ _ _, root γ 4) _ _ _ _ _ Hread).
    - constructor; [by exists hook_subject|done].
    - by iIntros (rs) "$ $".
  Qed.

  Variable fails : bool.
  Local Notation full := (name_full fails).
  Local Notation actual := (name_api fails).
  Local Notation m := (name_semantics fails).

  Lemma dynamic_reader :
    reader_update (Σ:=Σ) (name_lookup fails) (fetch_result fails) (fetch_world fails).
  Proof. destruct fails; [apply reader_failure|apply reader_success]. Qed.

  Theorem name_ready key f xs w :
    name_route f xs w = PythonFrame key ->
    stack_frame_ready actual name_bodies m γ field_heap extra key f xs w.
  Proof.
    intros Hentry. apply name_entry in Hentry as [-> ->].
    eapply (analyzed_on_stack full name_bodies name_route (callbacks (reject_call 7))
      γ field_heap extra key f _ _ (match key with CallerFrame => name_code | ReaderFrame => read_code end)).
    - by destruct key.
    - destruct key.
      + constructor; [by exists hook_object|done].
      + constructor; [by exists hook_object|]. constructor; [by exists hook_subject|].
        constructor; [by exists hook_object|done].
    - destruct key.
      + unfold name_code.
        eapply services_local with (v:=ObjectValue 2); first done.
        eapply services_local with (v:=ObjectValue 10); first done.
        eapply services_local with (v:=ObjectValue 11); first done.
        eapply services_request with (f:=10) (xs:=[11]) (stack:=[ObjectValue 2]).
        intros y t Hr. apply (relay_name_at fails) in Hr as [Hy ->].
        destruct fails; first done. injection Hy as ->.
        split; last done. intros _. apply renamed_support.
      + unfold read_code.
        eapply services_constant with (x:=2); first done.
        eapply services_name with (x:=6); first done.
        split; last done. intros _. apply (reader_support _ _ _ dynamic_reader).
  Qed.
End Ownership.
