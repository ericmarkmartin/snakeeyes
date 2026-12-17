From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Attributes CodeNames CheckGraph
  Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership MethodGraph.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionOwnership ExpressionBoundary ExpressionEntry FrameTrace
  FrameBody FrameExpression FrameArguments FrameOperations FrameResults FrameChecked
  ParticipantSum FrameMember MemberReadiness SavedGlobalModel GetterHeap GetterModel
  GetterProgram GetterTyping DoubleRead EagerProgram.

Import Eager.

Section Ready.
  Context `{!objectsG Σ nat}.
  Variable kind : failure.
  Variable γ : object_names.
  Local Notation member := (left_member (frames kind) services).
  Local Notation roots := (private_roots (access_extra γ)).
  Local Notation source := (source_ready (active kind) γ access_heap (access_extra γ)).

  Lemma eager_target_support held w :
    ⊢ supports_expression γ access_heap roots held w
      (global_effect (active kind) (ObjectValue 12)).
  Proof.
    iApply (support_graph_operation _ _ _ _ _ _ _ _
      (lift_value_at ObjectValue _ _ _ _ (target_at kind w))).
    - destruct w as [[|]|], kind; constructor; try done; by exists (global_plain []).
    - iIntros (rs) "Hs $".
      have Hclass : object_at (access_heap w) 1 (owner_record w) by done.
      have Hnext : live (access_heap w) 11 by exists (global_plain []).
      iMod (traced_put_attribute _ _ _ _ _ read_key _ Hclass Hnext with "Hs") as "Hs".
      by rewrite access_update.
  Qed.

  Lemma eager_getter_source d x c w :
    source (bodies Reads.Getter) [d;x;c] w.
  Proof.
    split; first by exists (lowered Reads.Getter); apply checked.
    split; first by apply check_roots_exact.
    apply open_call. eapply open_global with (x := 12) (key := target_key); first done.
    eapply open_determined; [apply eager_target_support|
      exact (lift_value_at ObjectValue _ _ _ _ (target_at kind w))|].
    destruct w as [[|]|]; first done.
    all: apply open_argument; eapply open_local with (v := ObjectValue d); first done.
    all: apply open_no_args; apply (invoke_objects _ _ [d]); last done.
    all: intros v after _; by exists v.
  Qed.

  (* The checked caller uses only locals, a string literal and
     positional calls. Its validity is independent of both dynamic
     callees, their arities and their behavior on a missing name. *)
  Theorem eager_ready key f xs w :
    dispatch f xs w = PythonFrame (inl key) ->
    stack_frame_ready (active kind) (λ _, bodies key) (semantics kind)
      γ access_heap (access_extra γ) (inl key) f xs w.
  Proof.
    intros Hsel. apply required in Hsel.
    apply (member_from_source (api kind) bodies (host kind) member dispatch
      access_native γ access_heap (access_extra γ) key).
    destruct key.
    - apply check_frame_sound; last by apply check_roots_exact. by rewrite Hsel.
    - apply check_frame_sound; last by apply check_roots_exact. by rewrite Hsel.
    - destruct xs as [|d [|x [|c [|y rest]]]]; try discriminate.
      apply eager_getter_source.
  Qed.
End Ready.
