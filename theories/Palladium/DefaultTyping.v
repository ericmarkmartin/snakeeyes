From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership RootList MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary ExpressionFrame FrameExpression FrameOperations FrameArguments FrameResults
  FrameBody FrameTrace SavedGlobalModel DefaultModel DefaultProgram.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition default_extra :=
    frame_facts γ default_heap (λ _ _, list_roots γ site_constants).
  Local Notation policy := (private_roots default_extra).
  Local Notation source := (source_ready actual_defaults γ default_heap default_extra).

  Lemma site_constants_live w : Forall (live (default_heap w)) site_constants.
  Proof.
    constructor; first by exists (global_plain []).
    constructor; first by exists global_receiver.
    constructor; [by exists (global_plain [])|done].
  Qed.

  (* The getter updates a single edge of function 3. The suspended
     caller can be holding that same function, a default value, or
     any number of aliases among its saved temporaries. *)
  Lemma default_support held w :
    ⊢ supports_expression γ default_heap policy held w
      (attribute_effect actual_defaults (ObjectValue 2) (ObjectValue 13)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (change_defaults w))).
    - unfold getter_reply. case_bool_decide.
      + constructor; [by exists (global_plain [])|done].
      + constructor; last done. destruct w as [[|] err].
        * by exists (global_plain [6]).
        * by exists global_receiver.
    - iIntros (rs) "Hs $".
      have Hfn : object_at (default_heap w) 3 (stored_function w) by done.
      have Htuple : live (default_heap w) (current_tuple (next_default w)).
      { destruct w as [[|] err]; [by exists (global_names [13])|by exists (global_names [12])]. }
      iMod (traced_put_attribute _ _ _ _ _ defaults_key _ Hfn Htuple with "Hs") as "Hs".
      by rewrite default_update.
  Qed.

  Lemma caller_ready w : source (default_bodies DefaultMain) [3] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      apply (Forall_app _ site_constants (name_ids target_names)). split.
      + apply site_constants_live.
      + exact (code_table_live _ _ _ _ _ (default_closed w) (proj1 (default_tables w))).
    - apply open_call. eapply open_constant with (x := 8); first done.
      apply open_argument. eapply open_local with (v := ObjectValue 3); first done.
      apply open_argument, open_attribute.
      eapply open_constant with (x := 2); first done.
      eapply open_constant with (x := 13); first done.
      eapply open_determined.
      + apply default_support.
      + exact (lift_value_at ObjectValue _ _ _ _ (change_defaults w)).
      + destruct (getter_reply w) as [x|e]; last done.
        apply open_argument. eapply open_literal with (x := 12) (key := target_key); first done.
        apply open_no_args. apply (invoke_objects _ _ [3;x;12]); last done.
        intros result next _. by exists result.
  Qed.

  (* x is already a local by the time the getter performs the
     second write. Its validity does not depend on the tuple edge. *)
  Lemma choose_ready x w : source (default_bodies DefaultSelect) [2;x] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [15]).
      exact (code_table_live _ _ _ _ _ (default_closed w) (proj2 (default_tables w))).
    - apply open_call, open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined.
      + apply default_support.
      + exact (lift_value_at ObjectValue _ _ _ _ (change_defaults w)).
      + destruct (getter_reply w) as [fn|e]; last done.
        apply open_argument. eapply open_local with (v := ObjectValue x); first done.
        apply open_no_args. apply (invoke_objects _ _ [x]); last done.
        intros result next _. by exists result.
  Qed.

  Lemma echo_ready x w : source (default_bodies DefaultEcho) [x] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; [by exists (global_plain [])|done].
    - eapply open_local with (v := ObjectValue x); [done|by exists x].
  Qed.

  Theorem default_ready key f xs w :
    default_dispatch f xs w = PythonFrame key ->
    stack_frame_ready actual_defaults default_bodies default_calls γ default_heap
      default_extra key f xs w.
  Proof.
    intros Hsel. apply default_frame_shape in Hsel. apply source_on_stack.
    destruct key; [destruct Hsel as [_ ->]|destruct Hsel as [_ [x ->]]|destruct Hsel as [_ [x ->]]].
    - apply caller_ready.
    - apply choose_ready.
    - apply echo_ready.
  Qed.
End Typing.
