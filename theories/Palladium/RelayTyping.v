From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership RootList.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionBoundary
  ExpressionFrame FrameExpression FrameOperations FrameArguments FrameResults FrameBody
  FramePolicy SavedGlobalModel SavedGlobalGraph SavedGlobalProgram SavedGlobalSupport
  RelayBinding.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Definition relay_extra w err :=
    (global_extra γ w err ∗ list_roots γ relay_captures)%I.
  Local Notation source := (source_ready actual_relay γ binding_heap relay_extra).
  Implicit Types (w : binding_state).

  Lemma relay_captures_live w : Forall (live (binding_heap w)) relay_captures.
  Proof.
    constructor; first by exists (global_plain []).
    constructor; [by exists global_receiver|done].
  Qed.

  (* No facts about the native callee's behavior enter these proofs.
     The argument need not be callable, and it can alias the callee. *)
  Lemma relay_outer_ready x w : source (relay_bodies RelayOuter) [x] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [16]).
      exact (code_table_live _ _ _ _ _ (binding_closed w) (proj1 (binding_tables w))).
    - apply open_call.
      eapply open_global with (x := 12) (key := target_key); first done.
      eapply open_determined.
      + iApply (support_private_frame _ _ (global_extra γ) (list_roots γ relay_captures)).
        iApply target_support.
      + exact (lift_value_at ObjectValue _ _ _ _ (target_at w)).
      + apply open_argument. eapply open_local with (v := ObjectValue x); first done.
        apply open_no_args. apply (invoke_objects _ _ [x]); last done.
        intros result next _. by exists result.
  Qed.

  (* Both captured references remain owned while the namespace entry
     changes. An exception bypasses Echo with that same edit in place. *)
  Lemma relay_thunk_ready w : source (relay_bodies RelayThunk) [] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor; first by exists (global_plain [15]).
      apply (Forall_app _ relay_captures (name_ids trigger_names)). split.
      + apply relay_captures_live.
      + exact (code_table_live _ _ _ _ _ (binding_closed w) (proj2 (binding_tables w))).
    - apply open_call. eapply open_constant with (x := 8); first done.
      apply open_argument, open_attribute.
      eapply open_constant with (x := 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined.
      + iApply (support_private_frame _ _ (global_extra γ) (list_roots γ relay_captures)).
        iApply switch_support.
      + exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w)).
      + destruct w; try done; apply open_no_args; apply (invoke_objects _ _ [2]); try done;
          intros result next _; by exists result.
  Qed.

  Theorem relay_ready key f xs w :
    relay_dispatch f xs w = PythonFrame key ->
    stack_frame_ready actual_relay relay_bodies relay_calls γ binding_heap relay_extra key f xs w.
  Proof.
    intros Hsel. apply relay_python in Hsel. apply source_on_stack.
    destruct key; [destruct Hsel as [_ [x ->]]|destruct Hsel as [_ ->]].
    - apply relay_outer_ready.
    - apply relay_thunk_ready.
  Qed.
End Typing.
