From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionExact ExpressionFrame FrameSteps FrameExact Block BlockControl BlockRuns.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable stmt : Expr.statement Name.

  Definition bindings_at bs locals w r t :=
    ∀ mode post, evaluate_bindings api table mode stmt bs locals w post <-> post r t.

  Lemma bind_exact name e bs locals w v mid r t :
    expression_at api table locals e w (Returned v) mid ->
    bindings_at bs ((name,v) :: locals) mid r t ->
    bindings_at ((name,e) :: bs) locals w r t.
  Proof.
    intros Hv Htail mode post. cbn [evaluate_bindings]. rewrite Hv. apply Htail.
  Qed.

  Lemma bind_error name e bs locals w err t :
    expression_at api table locals e w (Raised err) t ->
    bindings_at ((name,e) :: bs) locals w (Raised err) t.
  Proof. intros He mode post. cbn [evaluate_bindings]. by rewrite He. Qed.
End Source.

Lemma bind_return `{EqDecision Name} {W Id} (api : expression_runtime W Id)
    table (e : Expr.expression Name) locals w r t :
  expression_at api table locals e w r t ->
  bindings_at api table (Expr.Return e) [] locals w r t.
Proof. intros H mode post. by apply exact_return. Qed.

Section Block.
  Context `{EqDecision Name} {W Id Frame Native A B : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) A B.
  Local Notation m := (stack_semantics (mixed choose (block_participant api bodies) native)).
  Local Notation actual := (replace_calls api (call m)).

  Theorem exact_block key f xs w out after :
    let b := bodies key in
    let body := returning b in
    choose f xs w = PythonFrame key ->
    is_Some (lower_block b xs) ->
    bindings_at actual (body_pool body) (body_statement body) (initializers b)
      (body_locals body xs) w (tagged_exit ObjectValue out) after ->
    effect_at (call m f xs) w out after.
  Proof.
    intros b body Hentry Hlower Hbindings r t.
    rewrite (call_selected m _ _ _ _ Hentry) executed_block.
    change (is_Some (lower_block b xs) ∧ evaluate_block actual Possible b xs w
      (λ v u, v = tagged_exit ObjectValue r ∧ u = t) <-> r = out ∧ t = after).
    rewrite /evaluate_block Hbindings. destruct r, out; simpl; naive_solver.
  Qed.
End Block.
