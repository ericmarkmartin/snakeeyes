From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Boxing.
From SnakeEyes.Iris Require Import Contract Publication Ownership Size Effects Boxing.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  ExpressionEffects ExpressionMachine ExpressionBoundary SortServices SortOperations
  Block BlockCheck BlockTyping BlockRefinement ScalarClosure ScalarService
  ScalarDispatch NormalizeScalar NormalizeSize SavedGlobalModel SavedGlobalProgram
  BoxedModel BoxedHeap BoxedProgram BoxedSupport NormalizeLength.

Definition public_size mode := Length.length_call 1000 field_lookup field_missing (field_handler mode).

Section Service.
  Context `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}.
  Variable γ : object_names.
  Variable mode : length_mode.
  Local Notation api := (field_api mode).
  Local Notation extra := (integer_extra γ).
  Local Notation runtime := (graph_runtime integer_heap γ id extra).
  Local Notation handle := (logical_handle (root γ)).
  Local Notation direct := (expression_slot field_body []).
  Local Notation make := (box_length (max:=1000) cached_ints).
  Local Notation literal := (LoadNameLiteral 0).

  Lemma field_ready w :
    scalar_ready api 1000 γ integer_heap extra direct 2 w.
  Proof.
    split.
    - constructor; first by exists (global_plain [15]).
      constructor; [by exists (global_plain [])|done].
    - split.
      + exists (ReturnCode [ReadLocal 0; literal; LookupAttribute; MeasureLength]).
        split; first done. cbn [block_services].
        eapply services_local with (v:=ObjectValue 2); first done.
        eapply services_name with (x:=13); first done. split.
        * intros _. exact (length_switch_support γ false mode _ _).
        * intros v after Hstep.
          apply (lift_value_at ObjectValue _ _ _ _ (trigger_at w)) in Hstep as [Hv ->].
          have -> : v = ObjectValue 2 by destruct w; inversion Hv.
          eapply services_length; [exact (length_scalar γ false mode)|done].
      + intros r t Hr. apply (field_at mode w) in Hr as [-> _]. apply field_fits.
  Qed.

  (* The public action records only the bounded number or exception
     and post-state. The implementation runs the normalized program. *)
  Theorem field_size_spec δ :
    ⊢ generic_size_spec 1000 field_lookup field_missing (field_handler mode)
      (physical δ runtime) handle (transition_binding δ (generated_size mode)).
  Proof.
    apply (normalized_size_spec api 1000 γ integer_heap extra field_lookup field_missing
      (λ _ : unit, field_body) (λ _, []) (field_handler mode) δ).
    - intros [] x w Hslot. unfold field_lookup in Hslot.
      destruct (Nat.eqb_spec x 2) as [->|]; last done. apply field_ready.
    - intros [] x w r t Hslot Hrun. unfold field_lookup in Hslot.
      destruct (Nat.eqb_spec x 2) as [->|]; last done.
      apply scalar_method_source in Hrun as [_ Hrun]. apply (field_at mode w) in Hrun.
      by rewrite /field_handler field_number_iff.
    - apply (scalar_missing γ integer_heap extra 1000 field_lookup 18).
      + intros x w _. by exists (global_plain []).
      + by intros x w _; iIntros "$".
  Qed.

  Theorem field_boxed_spec δ :
    ⊢ boxed_size_spec cached_ints (physical δ runtime) (root γ) handle (public_size mode)
      (chain_binding (transition_binding δ (generated_size mode)) (operation_entry make δ)).
  Proof.
    iApply (from_size with "[] []").
    - iApply field_size_spec.
    - iApply (length_cache γ false mode δ).
  Qed.
End Service.
