From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace Lookup
  HookOverride RetainedHook Interop.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing TracingUpdates MethodGraph HookOverride.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionBoundary ExpressionTyping ExpressionFrame ExpressionEntry
  ExpressionHook ExpressionHookOwnership ExpressionRelayHook FrameOpenTyping FrameBody
  FrameCaller StackCallbacks.

Section Graph.
  Context `{!objectsG Σ nat}.
  Local Notation graph := (field_heap).
  Local Notation descriptor := 4.

  (* Object 4 has a separate owner throughout the stack execution. *)
  Definition callback_resources γ w (_ : option nat) : iProp Σ :=
    group_facts γ (records (graph w)) ∗ root γ descriptor.

  Definition reader_update model expected final :=
    effect_at (get model Attribute 2 6) hook_start expected final ∧
    ∀ γ rs, tracing_state γ (graph hook_start) rs ==∗
      tracing_state γ (graph final) (rs ⊎ {[+ field_identity expected +]}) ∗
      root γ (field_identity expected).

  Lemma reader_success :
    reader_update (retained_lookup plain_hooks) (Returned 6) retained_success.
  Proof.
    split; first apply retained_first. iIntros (γ rs) "Hs".
    iMod (traced_hook_value with "Hs") as "(Hs & Hd & Hv)".
    iFrame "Hv". by iApply (traced_drop with "Hs Hd").
  Qed.

  Lemma reader_failure :
    reader_update (retained_lookup propagate_base) (Raised tt) retained_error.
  Proof.
    split; first by apply retained_failure. iIntros (γ rs) "Hs".
    iMod (traced_hook_error with "Hs") as "(Hs & Hd & He)".
    iFrame "He". by iApply (traced_drop with "Hs Hd").
  Qed.

  Variable model : lookup_model hook_world nat unit.
  Variable expected : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hupdate : reader_update model expected final.
  Local Notation api := (callback_api model).
  Local Notation m := (callback_semantics model).
  Local Notation result := (field_result expected).
  Local Notation action := (lift_value ObjectValue (lookup_field api 2 6)).
  Local Notation policy γ := (private_roots (callback_resources γ)).

  Lemma reader_effect : effect_at action hook_start result final.
  Proof. apply lift_value_at, dynamic_attribute_at. exact (proj1 Hupdate). Qed.

  Lemma reader_support γ held :
    ⊢ supports_expression γ graph (policy γ) held hook_start action.
  Proof.
    iApply (supports_exact _ _ _ _ _ _ _ _ reader_effect).
    iIntros "[H Hheld]". iDestruct "H" as (outside) "(Hs & Hfacts & Hd)".
    iMod (proj2 Hupdate γ _ with "[$Hs $Hfacts]") as "([Hs Hfacts] & Hr)".
    iModIntro. iApply (recover_ledger γ graph (callback_resources γ)
      (result_roots result ++ held) final (pending result) _ with "Hs [$Hfacts $Hd] [Hheld Hr]").
    by destruct expected; rewrite /= list_roots_cons; iFrame.
  Qed.

  Lemma reader_ready γ f :
    stack_frame_ready api callback_bodies m γ graph (callback_resources γ)
      ReaderFrame f [] hook_start.
  Proof.
    exists read_code. split; first apply compile_read. split.
    { change (Forall (live (graph hook_start)) [12;2;6]).
      constructor; [by exists hook_object|]. constructor; [by exists hook_subject|].
      constructor; [by exists hook_object|done]. }
    have Hresult : frame_result (enter m (PythonFrame ReaderFrame) f []) hook_start result final.
    { exists (name_exception (λ _ : unit, 7) expected). split; first done.
      apply run_reader_frame. by apply (read_execution _ _ _ (proj1 Hupdate)). }
    apply reuse_expression. eapply type_constant with (x:=2); first done.
    eapply type_name with (x:=6) (key:=field_key); first done.
    eapply type_known with (r:=result) (after:=final).
    - apply reader_support.
    - exact reader_effect.
    - by destruct expected; first constructor.
  Qed.

  Theorem callback_ready γ key f xs w :
    callback_route f xs w = PythonFrame key ->
    stack_frame_ready api callback_bodies m γ graph (callback_resources γ) key f xs w.
  Proof.
    destruct key.
    - intros Hsel. destruct (callback_caller _ _ _ Hsel) as (fn & x & ->).
      eapply (caller_open _ _ _ _ _ _ _ _ _ _ _ 14); first done.
      + exists hook_object. by destruct w as [[] es].
      + intros out after Hcall. by apply run_caller_frame.
    - intros Hsel. apply callback_reader in Hsel as [-> ->]. apply reader_ready.
  Qed.
End Graph.
