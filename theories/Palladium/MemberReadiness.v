From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionOwnership ExpressionBoundary ExpressionEntry FrameControl FrameSteps FrameOpenTyping
  FrameBody FrameResults FrameProjection FrameLift ParticipantSum FrameMember
  OperandSort SortCheck SortServices SortTyping SortReuse NormalizeBody.

Section Host.
  Context `{EqDecision Name} {V Frame L A B Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime V Id.
  Variable bodies : L -> expression_body Name Id.
  Variable host : participant V Id Id Frame A B.
  Variable member : participant_embedding (frame_participant api bodies) host.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable native : participant V Id Id (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).
  Variable γ : object_names.
  Local Notation ready heap extra key :=
    (stack_frame_ready actual (λ _, bodies key) m γ heap extra (member_label member key)).

  (* A proof derived under another registry need not predict every
     host label. On actual returns we rebuild the entry evidence for
     this particular frame, including its object-valued exit. *)
  Lemma install_member_frame heap extra key f xs v code post :
    lower_frame (bodies key) xs = Some code ->
    Forall (live (heap v)) (body_roots (bodies key)) ->
    frame_typed actual (body_pool (bodies key)) (body_inputs xs) γ heap
      (private_roots extra) post [] code v ->
    (∀ r u, post r u -> object_exit r u) ->
    ready heap extra key f xs v.
  Proof.
    intros Hcode Hlive Htyped Hobj. exists code. split; first done. split; first done.
    eapply frame_reachable; first exact Htyped.
    intros r t n Hr Hrun. specialize (Hobj r t Hr). destruct r as [d|e].
    - destruct Hobj as [x ->]. exists (Returned x). split; first done.
      apply (executed_frame_member api bodies host member choose native).
      by exists code, n.
    - exists (Raised e). split; first done.
      apply (executed_frame_member api bodies host member choose native).
      by exists code, n.
  Qed.

  Theorem register_checked_frame {Other} (source : call_semantics V Id Id L Other)
      heap extra key f xs v code :
    analyze_frame (bodies key) (length xs) = Some code ->
    (∀ g ys w r u, call m g ys w r u -> call source g ys w r u) ->
    stack_frame_ready (replace_calls api (call source)) bodies source γ heap extra key f xs v ->
    ready heap extra key f xs v.
  Proof.
    intros Hchecked Hcalls Hready.
    destruct (ready_services bodies γ heap extra _ _ _ _ _ _ _ Hchecked Hready)
      as [Hlive Hservice].
    apply analyze_frame_iff in Hchecked as [Hcode Hsort].
    eapply (install_member_frame _ _ _ _ _ _ _ _ Hcode Hlive).
    - eapply (check_typed actual _ _ _ _ _ SharedCalls _ _ _ Hsort).
      eapply project_call_services; [exact Hcalls|exact Hservice].
    - intros [[x|z]|e] u Hkind; [by exists x|done|done].
  Qed.

  Context {W Other : Type}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable source : call_semantics W Id Id L Other.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).

  (* For a binding with a private state, lift the original open
     proof directly. Its nested calls can modify the private state. *)
  Theorem register_extended_frame key f xs v :
    frame_projection view valid steady high actual ->
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    valid v ->
    stack_frame_ready high bodies source γ heap extra key f xs (view v) ->
    ready graph resources key f xs v.
  Proof.
    intros Hprojection Hprivate Hv (code & Hcode & Hlive & Htyped).
    eapply (install_member_frame _ _ _ _ _ _ _ _ Hcode Hlive).
    - exact (lift_frame_typed view valid steady γ heap (private_roots extra) private Hprivate
        high actual Hprojection _ _ _ _ _ _ Hv Htyped).
    - intros r t [(out & -> & Hout) Hvalid]. destruct out as [x|e]; [by exists x|done].
  Qed.
End Host.
