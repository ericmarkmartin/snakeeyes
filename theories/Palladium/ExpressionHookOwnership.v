From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Lookup
  Attributes Methods AttributeHook HookOverride.
From SnakeEyes.Iris Require Import Ownership Tracing TracingUpdates MethodGraph HookOverride.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionTyping ExpressionGraph ExpressionHook.

Definition field_heap w := hook_graph (hook_stage w).
Definition field_identity (r : api_result nat unit) :=
  match r with Returned x => x | Raised _ => 7 end.

(* Record that the old descriptor is permanently retired, once the
   last call protecting it has returned. The frame supplies a distinct
   root for each occurrence of the receiver and literal. *)
Section Hooks.
  Context `{!objectsG Σ nat}.
  Definition old_descriptor (γ : object_names) w (_ : option nat) : iProp Σ :=
    match hook_stage w with HookRetired => retired γ 4 | _ => emp%I end.

  Definition field_policy reserve := tracing_policy field_heap reserve old_descriptor.

  Definition field_transition model w out after :=
    effect_at (get model Attribute 2 6) w out after ∧
    ∀ γ (rs : gmultiset nat), 4 ∉ rs ->
      tracing_state γ (field_heap w) rs -∗ old_descriptor γ w None ==∗
      tracing_state γ (field_heap after) (rs ⊎ {[+ field_identity out +]}) ∗
      root γ (field_identity out) ∗ old_descriptor γ after (pending (field_result out)).

  Lemma field_initial_transition :
    field_transition switching_lookup hook_start (Returned 6) hook_first.
  Proof.
    split; first apply first_hook. iIntros (γ rs Hfree) "Hs _".
    iMod (traced_first_hook γ rs Hfree with "Hs") as "(Hs & Hr & Hg & _)".
    iModIntro. by iFrame.
  Qed.

  Lemma field_changed_transition :
    field_transition switching_lookup hook_first (Returned 2) hook_second.
  Proof.
    split; first apply second_hook. iIntros (γ rs _) "Hs Hg".
    iMod (traced_second_hook with "Hs") as "(Hs & Hr & _)".
    iModIntro. by iFrame.
  Qed.

  (* The old fallback is released without entering its getter. Keep
     the raised exception rooted until after both descriptor drops. *)
  Lemma field_error_transition :
    field_transition propagate_lookup hook_start (Raised tt) hook_failed.
  Proof.
    split; first apply field_failure. iIntros (γ rs Hfree) "Hs _".
    iMod (traced_root _ _ _ 4 with "Hs") as "[Hs Hd]"; first by exists old_hook.
    iMod (traced_root _ _ _ 3 with "Hs") as "[Hs Hf]"; first by exists hook_object.
    iMod (traced_capture _ _ _ (Target 3 (Some 2)) with "Hs") as "[Hs Ht]".
    { split; [by exists hook_object|by exists hook_subject]. }
    iMod (traced_put_attribute γ (hook_graph HookInstalled) _ 0 (hook_type HookInstalled) getattr_name 5
      with "Hs") as "Hs"; [done|by exists hook_object|].
    iEval (fold changed_hook_type) in "Hs".
    iEval (rewrite hook_changed) in "Hs".
    iMod (traced_return _ _ _ _ 7 with "Hs Ht") as "[Hs He]"; first by exists hook_object.
    iEval (rewrite hook_exchange) in "Hs".
    iMod (traced_drop with "Hs Hf") as "Hs".
    iEval (rewrite hook_exchange) in "Hs".
    iMod (traced_last γ (hook_graph HookReplaced) (rs ⊎ {[+ 7 +]}) 4 old_hook (eq_refl _)
      with "Hs Hd") as "[Hs Hg]".
    { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton. naive_solver. }
    { rewrite hook_gone. by apply hook_closed. }
    iEval (rewrite hook_gone) in "Hs". iModIntro. by iFrame.
  Qed.

  (* Any surrounding expression may reuse the access. The call may
     change the class, so its continuation checks the successor world. *)
  Lemma type_field api table inputs reserve γ post stack code model w out after :
    lookup_field api = dynamic_attribute model (λ _,7) ->
    field_transition model w out after ->
    4 ∉ reserve -> 4 ∉ active_roots table inputs stack ->
    (match field_result out with
     | Returned v => expression_typed api table inputs γ field_heap (field_policy reserve γ)
         post (v :: stack) code after
     | Raised e => post (Raised e) after
     end) ->
    expression_typed api table inputs γ field_heap (field_policy reserve γ) post
      (ObjectValue 6 :: ObjectValue 2 :: stack) (LookupAttribute :: code) w.
  Proof.
    intros Hapi [Hknown Hstep] Hfree Hstack Hnext.
    set args := (ObjectValue 6 :: ObjectValue 2 :: stack).
    have Ha : effect_at (instruction_effect api table inputs LookupAttribute args)
        w (field_result out) after.
    { change (effect_at (lift_value ObjectValue (lookup_field api 2 6)) w (field_result out) after).
      rewrite Hapi. by apply lift_value_at, dynamic_attribute_at. }
    eapply type_known; [|exact Ha|exact Hnext].
    iApply (supports_traced _ _ _ _ _ _ _ _ _ (field_identity out) Ha); first by destruct out.
    iApply Hstep. rewrite gmultiset_elem_of_disj_union elem_of_list_to_set_disj.
    change (¬ (4 ∈ reserve ∨ 4 ∈ 6 :: 2 :: active_roots table inputs stack)).
    rewrite !elem_of_cons. naive_solver.
  Qed.
End Hooks.
