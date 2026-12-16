From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects CodeNames Interop.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionOwnership
  ExpressionBoundary ExpressionFrame FrameSteps FrameBody FrameExpression FrameOperations
  FrameArguments FrameResults FrameLift SavedGlobalModel SavedGlobalGraph SavedGlobalProgram
  SavedGlobalSupport RoutedField.

(* Frame off any fixed reserve through an operation that was already
   proved for arbitrary outside roots. The operation does not gain
   access to the reserved capabilities. *)
Lemma support_with_reserve {W} `{Countable Id, !objectsG Σ Id}
    γ (heap : W -> object_heap Id) extra (R : iProp Σ) held w action :
  supports_expression γ heap (private_roots extra) held w action -∗
  supports_expression γ heap (private_roots (λ v e,(extra v e ∗ R)%I)) held w action.
Proof.
  iIntros "Hsupport".
  iApply (lift_support id (λ _ : W,True) (λ _ _,True) γ heap (private_roots extra)
    (λ _ _,R) ltac:(by iIntros (v t e _ _ _) "$") held w action action with "Hsupport").
  - done.
  - intros v _. split; first by auto. by intros.
Qed.

Import FieldDispatch.
Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.

  (* Code 6 remains installed even when the descriptor displaces the
     only object in the namespace whose record had an edge to it. *)
  Definition routed_extra w e := (global_extra γ w e ∗ root γ 6)%I.
  Local Notation source := (source_ready actual γ binding_heap routed_extra).

  Lemma routed_source w : source body inputs w.
  Proof.
    split; first by exists ops; apply lowered. split.
    - constructor; first by exists (global_plain [15]).
      exact (code_table_live _ _ _ _ _ (binding_closed w) (proj2 (binding_tables w))).
    - cbn [body body_statement]. apply open_call.
      eapply open_local with (v:=ObjectValue 8); first done.
      apply open_argument, open_attribute, open_call.
      eapply open_local with (v:=ObjectValue 8); first done.
      apply open_argument. eapply open_local with (v:=ObjectValue 2); first done.
      apply open_no_args, (invoke_objects _ _ [2]); last done.
      intros x t Hx. apply (echo w) in Hx as [[= ->] ->].
      eapply open_literal with (x:=13) (key:=trigger_key); first done.
      eapply open_determined; [|exact (lift_value_at ObjectValue _ _ _ _ (trigger_at w))|].
      + iApply support_with_reserve. iApply switch_support.
      + destruct w; try done.
        all: apply open_no_args, (invoke_objects _ _ [2]); last done.
        all: intros y final _; by exists y.
  Qed.

  Theorem routed_ready key f xs w :
    select f xs w = PythonFrame key ->
    stack_frame_ready actual bodies calls γ binding_heap routed_extra key f xs w.
  Proof.
    unfold select. case_bool_decide as Hmain; last by case_bool_decide.
    destruct Hmain as [-> ->]. intros _. apply source_on_stack. apply routed_source.
  Qed.
End Typing.
