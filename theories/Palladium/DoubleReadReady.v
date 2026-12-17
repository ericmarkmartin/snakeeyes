From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects CheckGraph Interop NativeExamples.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionBoundary ExpressionEntry FrameBody FrameExpression FrameArguments FrameOperations
  FrameResults FrameChecked ParticipantSum FrameMember MemberReadiness SavedGlobalModel
  GetterHeap GetterModel GetterProgram GetterTyping DoubleRead DoubleReadTyping.

Import Reads.

Section Ready.
  Context `{!objectsG Σ nat}.
  Variable first : bool.
  Variable γ : object_names.
  Local Notation member := (left_member (python first) access_service).
  Local Notation source := (source_ready (active first) γ access_heap (access_extra γ)).

  Lemma read_getter_source d x c w :
    source (bodies first Getter) [d;x;c] w.
  Proof.
    split; first by exists (lowered first Getter); apply checked.
    split; first by apply check_roots_exact.
    apply open_call. eapply open_global with (x := 12) (key := target_key); first done.
    eapply open_determined; [apply access_target_support|
      exact (lift_value_at ObjectValue _ _ _ _ (access_target_at w))|].
    destruct w as [[|]|]; first done.
    all: apply open_argument; eapply open_local with (v := ObjectValue d); first done.
    all: apply open_no_args; apply (invoke_objects _ _ [d]); last done.
    all: intros v after _; by exists v.
  Qed.

  (* The operand proof discharges the caller at its checked layout.
     Selection also permits arbitrary borrowed aliases and recursive
     callees. A guard hit is not required for frame safety. *)
  Theorem read_stack_ready key f xs w :
    dispatch f xs w = PythonFrame (inl key) ->
    stack_frame_ready (active first) (λ _, bodies first key) (semantics first)
      γ access_heap (access_extra γ) (inl key) f xs w.
  Proof.
    intros Hsel. apply required in Hsel. destruct key.
    - destruct xs as [|p [|read [|x [|y rest]]]]; try discriminate.
      eapply (install_member_frame access_api (bodies first) (host first)
        member dispatch access_native γ access_heap (access_extra γ) Both).
      + apply checked. done.
      + by apply check_roots_exact.
      + exact (read_pair_typed γ first p read x w).
      + intros r t ([y|e] & -> & H); last done. by exists y.
    - apply (member_from_source access_api (bodies first) (host first)
        member dispatch access_native γ access_heap (access_extra γ) Pick).
      apply check_frame_sound; last by apply check_roots_exact.
      rewrite Hsel. by destruct first.
    - apply (member_from_source access_api (bodies first) (host first)
        member dispatch access_native γ access_heap (access_extra γ) Getter).
      destruct xs as [|d [|x [|c [|y rest]]]]; try discriminate.
      apply read_getter_source.
  Qed.
End Ready.
