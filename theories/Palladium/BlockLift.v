From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionOwnership
  FrameOpenTyping FrameResults FrameProjection FrameLift SortServices SortTyping
  SegmentEffect Block BlockCompiler BlockTyping.

Section Reachable.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Local Notation typed := (segments_typed api table γ heap policy SharedCalls).

  Lemma segments_reachable (pre post : expression_result Id -> W -> Prop) program inputs w :
    typed pre program inputs w ->
    (∀ r t, pre r t ->
      run_segments api table Possible program inputs w (λ out u, out = r ∧ u = t) -> post r t) ->
    typed post program inputs w.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *;
      cbn [segments_typed typing_for]; intros Htyped Hpost.
    - eapply frame_reachable; first exact Htyped.
      intros r t k Hr Hrun. apply Hpost; first done.
      apply segment_possible. exists r, t. split; [by exists k|done].
    - eapply frame_reachable; first exact Htyped. intros [v|e] t k Hr Hrun.
      + apply (IH _ t Hr). intros out u Hout Hu. apply Hpost; first done.
        apply segment_possible. exists (Returned v), t. split; [by exists k|done].
      + apply Hpost; first done. apply segment_possible.
        exists (Raised e), t. split; [by exists k|done].
  Qed.
End Reachable.

Section Lift.
  Context {W V : Type} `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable policy : root_policy Σ W Id.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (extended_policy view policy private).
  Hypothesis Hprivate : ∀ v t e, valid v -> valid t -> steady v t ->
    private v None ==∗ private t e.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Hypothesis Hprojection : frame_projection view valid steady high low.
  Variable table : pools Id.
  Variable post : expression_result Id -> W -> Prop.

  (* The result of each segment can flow into any number of later
     operands. Only the public state and the private invariant survive
     an arbitrary nested call. *)
  Theorem lift_segments program inputs v :
    valid v ->
    segments_typed high table γ heap policy SharedCalls post program inputs (view v) ->
    segments_typed low table γ graph resources SharedCalls
      (λ r t, post r (view t) ∧ valid t) program inputs v.
  Proof.
    induction program as [code|code rest IH] in inputs,v |- *;
      cbn [segments_typed typing_for]; intros Hv Htyped.
    - exact (lift_frame_typed view valid steady γ heap policy private Hprivate
        high low Hprojection _ _ _ _ _ _ Hv Htyped).
    - eapply frame_reachable.
      + exact (lift_frame_typed view valid steady γ heap policy private Hprivate
          high low Hprojection _ _ _ _ _ _ Hv Htyped).
      + intros [x|e] t k [Hx Ht] _; last done. by apply IH.
  Qed.
End Lift.
