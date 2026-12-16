From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionLower ExpressionCompiler
  ExpressionExact ExpressionOwnership FrameExact SortServices SegmentEffect Block BlockTyping.

(* Use exact source proofs to discharge the hypotheses about the
   executed prefix in block_services. In particular, an operation
   after a callback may need stronger evidence than a sort tag. *)
Section Witness.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable e : Expr.expression Name.

  Lemma exact_segment code w r t :
    emit_expression (frame_layout table locals) e = Some code ->
    expression_at api table locals e w r t ->
    effect_at (segment_effect api table locals.*2 code) w r t.
  Proof.
    intros Hcode Hexact out after.
    have H := compile_return api table locals Possible (Expr.Return e) code w
      (λ v u, v = out ∧ u = after) Hcode.
    rewrite segment_possible (exact_return _ _ _ _ _ _ _ _ _ Hexact) in H.
    naive_solver.
  Qed.
End Witness.

Section Services.
  Context {W : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable roots : root_policy Σ W Id.
  Variable policy : call_policy.
  Local Notation sites := (block_services api table γ heap roots policy).

  Lemma services_save code rest inputs w r t :
    effect_at (segment_effect api table inputs code) w r t ->
    services api table inputs γ heap roots policy [] code w ->
    (∀ v, r = Returned v -> sites rest (v :: inputs) t) ->
    sites (SaveCode code rest) inputs w.
  Proof.
    intros Hrun Hcode Hnext. split; first done.
    intros v after Hv. apply Hrun in Hv as [Hv ->]. by apply Hnext.
  Qed.
End Services.
