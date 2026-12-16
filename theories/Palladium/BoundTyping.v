From Stdlib Require Import String Lia.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace CodeNames Methods
  Interop NativeStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEffects
  ExpressionBoundary FrameSteps FrameBody FrameExpression FrameOperations FrameArguments
  FrameResults FrameChecked StackProgram SavedGlobalModel SavedGlobalProgram CapturedMethod
  BoundGraph BoundDescriptor BoundProgram BoundOwnership.

Local Open Scope string_scope.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation source := (source_ready actual_method γ method_heap (method_extra γ)).

  Local Ltac registered_code :=
    rewrite /object_at prior_entries; [done|cbn [code_identity method_bodies global_bodies]; lia].

  Lemma switch_method_ready w : source (method_bodies MethodSwitch) [2] w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor.
      + exists (global_plain [15]). registered_code.
      + exact (code_table_live _ _ _ _ _ (method_closed w) (proj2 (method_tables w))).
    - cbn [method_bodies global_bodies body_statement]. apply open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 13) (key := trigger_key); first done.
      eapply open_determined; [apply edit_method_support|exact (lift_value_at ObjectValue
        _ _ _ _ (replace_target_at w))|].
      destruct w as [[] history]; [by exists 2|done|by exists 2].
  Qed.

  (* Materialize the method first. This temporary remains on the
     operand stack while switch mutates the class, calls out, or raises. *)
  Lemma outer_method_ready w : source (method_bodies MethodOuter) method_args w.
  Proof.
    split; first by eexists; reflexivity. split.
    - constructor.
      + exists (global_plain [16]). registered_code.
      + exact (code_table_live _ _ _ _ _ (method_closed w) (proj1 (method_tables w))).
    - apply open_call, open_attribute.
      eapply open_local with (v := ObjectValue 2); first done.
      eapply open_literal with (x := 12) (key := target_key); first done.
      eapply open_determined; [apply bind_method_support|exact (lift_value_at ObjectValue
        _ _ _ _ (bind_target_at w))|].
      apply open_argument, open_call. eapply open_local with (v := ObjectValue 3); first done.
      apply open_argument. eapply open_local with (v := ObjectValue 2); first done.
      apply open_no_args. apply (invoke_objects _ _ [2]); last done.
      intros y after _. apply open_no_args. apply (invoke_objects _ _ [y]); last done.
      intros result final _. by exists result.
  Qed.

  Theorem method_ready key f xs w :
    method_dispatch f xs w = PythonFrame key ->
    stack_frame_ready actual_method method_bodies method_calls γ method_heap (method_extra γ)
      key f xs w.
  Proof.
    intros Hsel. apply method_python in Hsel.
    destruct key as [| | | |fn].
    - destruct Hsel as [-> ->]. apply source_on_stack, outer_method_ready.
    - destruct Hsel as [-> ->]. apply source_on_stack, switch_method_ready.
    - destruct Hsel as [-> Hlen]. apply checked_on_stack; first by rewrite Hlen.
      constructor; [exists (global_plain []); registered_code|done].
    - destruct Hsel as [-> Hlen]. apply checked_on_stack; first by rewrite Hlen.
      constructor; [exists (global_plain []); registered_code|done].
    - destruct Hsel as [Hlen Hreg].
      have Hnames : NoDup ["value"].
      { rewrite NoDup_cons elem_of_nil NoDup_nil. tauto. }
      eapply (adapter_ready method_api method_bodies method_dispatch (callbacks (reject_call 7))
        (BoundForward fn) 18 ["value"] (Target fn (Some 2)) eq_refl Hnames γ
        method_heap (method_extra γ) 0 f xs w).
      + done.
      + apply method_closed.
      + exists (global_plain []). registered_code.
      + destruct w as [phase history]. by apply registered_record.
  Qed.
End Typing.
