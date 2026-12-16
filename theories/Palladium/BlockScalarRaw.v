From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Interop Attributes.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionExact ExpressionOwnership ExpressionBoundary OperandSort SortServices
  SortOperations Block BlockExact BlockTyping BlockObservation BlockSafety BlockRefinement
  SavedGlobalModel SavedGlobalProgram BoxedModel BoxedHeap BoxedProgram BoxedSupport
  BlockScalar BlockScalarRuns BlockScalarOwnership.

Local Open Scope string_scope.

Definition raw_across mode w : expression_result nat :=
  match first_length BoxSaved mode w with
  | Raised e => Raised e
  | Returned n =>
      match switch_answer w with
      | Raised e => Raised e
      | Returned _ => Returned (ScalarValue (length_Z n))
      end
  end.
Definition raw_after mode w := snapshot_world BoxSaved mode w.

Section Semantics.
  Variable mode : length_mode.
  Local Notation api := (length_interface BoxSaved mode).
  Local Notation inputs := (body_inputs length_args).
  Local Notation held := (input_roots target_table inputs).

  Lemma return_saved w :
    bindings_at api target_table (Expr.Return (Expr.Local "saved"))
      (initializers raw_block) snapshot_args w (raw_across mode w) (raw_after mode w).
  Proof.
    have Hfirst := save_length BoxSaved mode BoxSaved w.
    unfold raw_across, raw_after, snapshot_world.
    destruct (first_length BoxSaved mode w) as [n|e]; last by eapply bind_error.
    eapply bind_exact with (v:=saved_value BoxSaved n) (mid:=w); first exact Hfirst.
    have Hchange := switch_with_saved BoxSaved mode (saved_value BoxSaved n) w.
    destruct (switch_answer w) as [x|err]; last by eapply bind_error.
    eapply bind_exact with (v:=ObjectValue x) (mid:=EchoInstalled); first exact Hchange.
    by apply bind_return, exact_local.
  Qed.

  (* The total transition used by this internal operation is exactly
     the shared-stack call to Python switch. It has the same graph
     update as the underlying attribute access on every exit. *)
  Lemma raw_services `{!objectsG Σ nat, !ghost_varG Σ (machine_state binding_state nat)}
      γ w :
    block_services api target_table γ integer_heap (private_roots (integer_extra γ))
      AtomicCalls raw_segments inputs w.
  Proof.
    split; first apply (save_measure_sites γ BoxSaved mode AtomicCalls BoxSaved).
    intros saved t Hsaved. split; last by intros; apply no_services.
    eapply services_local with (v:=ObjectValue 3); first done.
    eapply services_local with (v:=ObjectValue 2); first done.
    split; last done. intros _.
    iApply (supports_equivalent with "[]"); last iApply (length_switch_support γ false mode).
    intros r after.
    change (lift_value ObjectValue (call (length_semantics BoxSaved mode) 3 [2]) t r after <->
      lift_value ObjectValue (generic_get switch_attributes 2 13) t r after).
    by rewrite (lift_value_at _ _ _ _ _ (length_change _ _ _))
      (lift_value_at _ _ _ _ _ (trigger_at _)).
  Qed.

  Local Definition resources : gFunctors :=
    #[objectsΣ nat; ghost_varΣ (machine_state binding_state nat)].
  Definition raw_post w out t := out = raw_across mode w ∧ t = raw_after mode w.
  Local Notation result w := (block_exit target_table integer_heap (raw_post w) inputs).

  Theorem raw_verified w :
    evaluate_block api Required raw_block length_args w (result w) ∧
    ∃ r t, block_effect api target_table raw_segments inputs w r t ∧ result w r t.
  Proof.
    apply (analyzed_block_graph api raw_block length_args integer_heap (raw_post w)
      resources integer_extra integer_reserve raw_segments w ScalarSort).
    - done.
    - apply integer_closed.
    - constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain []).
      constructor; first by exists (global_plain [4;11]).
      constructor; [by exists global_receiver|done].
    - by iIntros (γ) "H _ Hreserve"; iFrame.
    - intros γ. apply raw_services.
    - intros r t _ Hrun. apply (return_saved w) in Hrun. by destruct Hrun as [<- <-].
  Qed.
End Semantics.

Example raw_still_300 mode :
  block_effect (length_interface BoxSaved mode) target_table raw_segments
    (body_inputs length_args) PickInstalled (Returned (ScalarValue 300)) EchoInstalled.
Proof.
  destruct (proj2 (raw_verified mode PickInstalled)) as (r & t & Hrun & [-> ->] & _).
  by destruct mode.
Qed.

Example raw_raises mode :
  block_effect (length_interface BoxSaved mode) target_table raw_segments
    (body_inputs length_args) PickAndRaise (Raised 7) EchoInstalled.
Proof.
  destruct (proj2 (raw_verified mode PickAndRaise)) as (r & t & Hrun & [-> ->] & _).
  by destruct mode.
Qed.
