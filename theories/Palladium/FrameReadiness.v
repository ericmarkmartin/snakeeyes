From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionBoundary ExpressionEntry ExpressionBody FrameControl FrameSteps FrameStackRuns
  FrameOpenTyping FrameBody FrameResults FrameProjection FrameLift.

Section Ready.
  Context `{EqDecision Name} {W V Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable base : expression_runtime V Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable native : participant V Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant base bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls base (call m)).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).
  Local Notation ready := (stack_frame_ready actual bodies m γ graph resources).

  Hypothesis Hprojection : frame_projection view valid steady high actual.
  Hypothesis Hprivate : ∀ v t e, valid v -> valid t -> steady v t ->
    private v None ==∗ private t e.

  (* A source proof can depend on facts about the public result, the
     committed world and the identity of a raised exception. To supply
     the *concrete* exit predicate, use only reachable results of the
     actual extended machine. No converse call simulation is needed. *)
  Lemma frame_entry_lift key f xs v code action :
    valid v ->
    lower_frame (bodies key) xs = Some code ->
    Forall (live (heap (view v))) (body_roots (bodies key)) ->
    frame_typed high (body_pool (bodies key)) (body_inputs xs) γ heap (private_roots extra)
      (frame_result action (view v)) [] code (view v) ->
    ready key f xs v.
  Proof.
    intros Hv Hcode Hlive Htyped. exists code. split; first done. split; first done.
    eapply frame_reachable.
    - exact (lift_frame_typed view valid steady γ heap (private_roots extra) private Hprivate
        high actual Hprojection _ _ _ _ _ _ Hv Htyped).
    - intros r t n [(out & -> & Hpublic) Hvalid] Hrun.
      exists out. split; first done. apply executed_python.
      exists code, n. split; first done. by destruct out.
  Qed.

  Theorem extend_frame_ready key f xs v action :
    valid v ->
    frame_ready high (bodies key) γ heap extra xs (view v) action ->
    ready key f xs v.
  Proof.
    intros Hv (code & Hlower & Hroots & Htyped).
    eapply (frame_entry_lift key f xs v code action); try done.
    by apply reuse_expression.
  Qed.

  Theorem extend_stack_frame {Other} (original : call_semantics W Id Id Frame Other) key f xs v :
    valid v ->
    stack_frame_ready high bodies original γ heap extra key f xs (view v) ->
    ready key f xs v.
  Proof.
    intros Hv (code & Hlower & Hroots & Htyped).
    exact (frame_entry_lift _ _ _ _ _ _ Hv Hlower Hroots Htyped).
  Qed.
End Ready.
