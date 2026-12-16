From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionLower ExpressionRuns ExpressionFrame FrameControl FrameSteps
  FrameStackRuns ExpressionExact.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation lang := (expression_machine api table locals.*2).

  Lemma exact_return e w out after mode post :
    expression_at api table locals e w out after ->
    evaluate_return api table locals mode (Expr.Return e) w post <-> post out after.
  Proof.
    intros H. cbn [evaluate_return]. by rewrite H; destruct out.
  Qed.

  (* Includes scalar and object returns in the standalone machine. *)
  Theorem exact_lowered e w out after code :
    lower_return (frame_layout table locals) (Expr.Return e) = Some code ->
    expression_at api table locals e w out after ->
    adequate (Λ:=lang) NotStuck (Evaluating [] code) (w,None)
      (λ r σ, r = out ∧ σ = (after,pending out)) ∧
    (∃ k, nsteps (Λ:=lang) k ([Evaluating [] code],(w,None)) []
      ([Complete out],(after,pending out))).
  Proof.
    intros Hcode H. split.
    - rewrite -(lower_return_safe _ _ _ _ _ Hcode). by apply (exact_return _ _ _ _ _ _ H).
    - rewrite -(lower_return_possible _ _ _ _ _ Hcode). by apply (exact_return _ _ _ _ _ _ H).
  Qed.
End Source.

Section Frame.
  Context `{EqDecision Name} {W Id : Type}.
  Variable body : expression_body Name Id.
  Variable api : expression_runtime W Id.

  Theorem exact_frame xs w out after :
    is_Some (lower_frame body xs) ->
    match body_statement body with
    | Expr.Return e => expression_at api (body_pool body) (body_locals body xs)
        e w (tagged_exit ObjectValue out) after
    end ->
    effect_at (frame_execution body api xs) w out after.
  Proof.
    intros [code Hcode] H out' next. rewrite (frame_execution_source _ _ _ _ _ _ _ Hcode).
    destruct (body_statement body) as [e]. rewrite (exact_return _ _ _ _ _ _ _ _ _ H).
    destruct out, out'; simpl; naive_solver.
  Qed.
End Frame.

Section Mixed.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  Theorem exact_python key f xs w out after :
    choose f xs w = PythonFrame key ->
    is_Some (lower_frame (bodies key) xs) ->
    match body_statement (bodies key) with
    | Expr.Return e => expression_at actual (body_pool (bodies key)) (body_locals (bodies key) xs)
        e w (tagged_exit ObjectValue out) after
    end ->
    effect_at (call m f xs) w out after.
  Proof.
    intros Hchoose Hcode He r u.
    rewrite (call_selected m _ _ _ _ Hchoose) executed_python.
    by apply (exact_frame _ _ _ _ _ _ Hcode He).
  Qed.
End Mixed.
