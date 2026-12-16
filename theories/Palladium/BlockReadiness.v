From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionBoundary ExpressionEntry ExpressionProduct FrameSteps
  FrameProjection FrameProducts SortServices Block BlockCompiler BlockControl
  BlockRuns BlockTyping BlockBody BlockLift.

Section Ready.
  Context `{EqDecision Name} {W V Frame Other Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable base : expression_runtime V Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable original : call_semantics W Id Id Frame Other.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable native : participant V Id Id (option Native) C K.
  Local Notation python := (block_participant base bodies).
  Local Notation m := (stack_semantics (mixed choose python native)).
  Local Notation actual := (replace_calls base (call m)).
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).

  Theorem extend_block_ready key f xs v :
    frame_projection view valid steady high actual ->
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    valid v ->
    block_ready high bodies original γ heap extra key f xs (view v) ->
    block_ready actual bodies m γ graph resources key f xs v.
  Proof.
    intros Hprojection Hprivate Hv (program & Hlower & Hlive & Htyped).
    exists program. split; first done. split; first done.
    eapply segments_reachable.
    - exact (lift_segments view valid steady γ heap (private_roots extra) private Hprivate
        high actual Hprojection _ _ _ _ _ Hv Htyped).
    - intros r t [(out & -> & _) _] Hrun. exists out. split; first done.
      apply executed_block. split; first by exists program.
      by rewrite (compile_block _ _ _ _ _ _ _ Hlower).
  Qed.
End Ready.

Section Product.
  Context `{EqDecision Name} {W Frame Other Native C K S : Type}
    `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable high : call_semantics W Id Id Frame Other.
  Variable choose : Id -> list Id -> W * S -> destination Frame Native.
  Variable native : participant (W*S) Id Id (option Native) C K.
  Variable valid : W * S -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : S -> iProp Σ.
  Local Notation original := (replace_calls api (call high)).
  Local Notation base := (extend_expression S api).
  Local Notation low := (stack_semantics (mixed choose (block_participant base bodies) native)).
  Local Notation actual := (replace_calls base (call low)).

  Theorem block_product key f xs v :
    (∀ v t, v.2 = t.2 -> valid v -> valid t) ->
    projects_calls fst valid (call high) (call low) ->
    valid v -> block_ready original bodies high γ heap extra key f xs v.1 ->
    block_ready actual bodies low γ (λ z, heap z.1)
      (λ z e, (extra z.1 e ∗ private z.2)%I) key f xs v.
  Proof.
    intros Hvalid Hcalls.
    refine (extend_block_ready fst valid _ original base bodies high choose native γ heap extra
      (λ v _, private v.2) key f xs v (projection_product _ _ _ _ Hvalid Hcalls) _).
    intros a b e _ _ Hab. rewrite Hab. by iIntros "$".
  Qed.
End Product.
