From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionMachine
  ExpressionFrame ExpressionBoundary FrameControl FrameSteps FrameOperands FrameBody
  FrameProjection SortServices SortReuse FutureFrame FutureProgram.

Section Readiness.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable full small : expression_runtime W Id.
  Hypothesis Hreg : path_registry choose bodies native full small.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation m base := (stack_semantics (mixed choose (frame_participant base bodies) native)).
  Local Notation api base := (replace_calls base (call (m base))).
  Local Notation ready base := (stack_frame_ready (api base) bodies (m base) γ heap extra).
  Local Notation path := (path_services full small (call (m full))).

  Lemma path_ordinary table inputs stack op code w :
    path table inputs stack (op::code) w -> ordinary op ->
    instruction_effect (api full) table inputs op stack =
    instruction_effect (api small) table inputs op stack.
  Proof.
    intros [Hsame _] Hordinary. specialize (Hsame Hordinary). by destruct op.
  Qed.

  Lemma path_outcome table inputs stack op code w r t :
    path table inputs stack (op::code) w ->
    (instruction_effect (api full) table inputs op stack w r t <->
     instruction_effect (api small) table inputs op stack w r t).
  Proof.
    intros Hp. destruct op as [| | | | |n| | |];
      try by rewrite (path_ordinary _ _ _ _ _ _ Hp).
    rewrite !request_effect. destruct (decode_request n stack) as [[[f xs] rest]|]; last done.
    rewrite !lift_value_exact. cbn [replace_calls call_object].
    by setoid_rewrite (path_calls _ _ _ _ _ Hreg).
  Qed.

  (* Transfer the same roots and obligations at each reached operation.
     The two machines may offer different services at operand stacks
     that are excluded by earlier results. *)
  Lemma path_obligations table inputs stack code w :
    path table inputs stack code w ->
    (services (api full) table inputs γ heap (private_roots extra) SharedCalls stack code w <->
     services (api small) table inputs γ heap (private_roots extra) SharedCalls stack code w).
  Proof.
    induction code as [|op rest IH] in stack,w |- *; first done.
    intros Hp. split; intros [Hown Hnext]; split.
    - intros Hneeded. unfold owns_operation.
      rewrite -(path_ordinary _ _ _ _ _ _ Hp); [by apply Hown|by destruct op].
    - intros y t Hr. apply (path_outcome _ _ _ _ _ _ _ _ Hp) in Hr.
      apply (proj1 (IH _ _ (proj2 Hp _ _ Hr))). by apply Hnext.
    - intros Hneeded. unfold owns_operation.
      rewrite (path_ordinary _ _ _ _ _ _ Hp); [by apply Hown|by destruct op].
    - intros y t Hr. apply (proj2 (IH _ _ (proj2 Hp _ _ Hr))).
      apply Hnext. by apply (path_outcome _ _ _ _ _ _ _ _ Hp).
  Qed.

  Theorem path_ready key f xs w :
    choose f xs w = PythonFrame key ->
    (ready full key f xs w <-> ready small key f xs w).
  Proof.
    intros Hsel. destruct (Hreg _ _ _ _ Hsel) as (code & Hcheck & Hp).
    by rewrite (readiness_iff full bodies γ heap extra choose native _ _ _ _ _ Hcheck)
      (readiness_iff small bodies γ heap extra choose native _ _ _ _ _ Hcheck)
      (path_obligations _ _ _ _ _ Hp).
  Qed.
End Readiness.
