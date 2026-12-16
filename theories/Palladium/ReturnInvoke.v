From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionInterop ExpressionFrame FrameControl FrameSteps FrameStackRuns ExpressionExact.

Section Return.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable callee : Expr.expression Name.
  Variable args : list (Expr.expression Name).
  Variable f : Id.
  Variable xs : list Id.
  Variable w mid ready : W.
  Hypothesis Hf : expression_at api table locals callee w (Returned (ObjectValue f)) mid.
  Hypothesis Hargs : arguments_at api table locals args mid (Returned xs) ready.

  (* The operands can have effects. The selected call remains fully
     relational. In particular a callee may choose fresh addresses,
     propagate an exception, or have no completed run. *)
  Theorem return_invoke mode post :
    evaluate_return api table locals mode (Expr.Return (Expr.Call callee args)) w post <->
      observe_effect mode (call_object api f xs) ready
        (λ v, post (Returned (ObjectValue v))) (λ e, post (Raised e)).
  Proof.
    cbn [evaluate_return evaluate]. unfold followed.
    by rewrite Hf /= Hargs /dispatch_exit /call_effect as_objects_values observe_lift.
  Qed.
End Return.

Section Mixed.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  Theorem python_invoke key g ys w callee args f xs mid ready :
    choose g ys w = PythonFrame key ->
    is_Some (lower_frame (bodies key) ys) ->
    body_statement (bodies key) = Expr.Return (Expr.Call callee args) ->
    expression_at actual (body_pool (bodies key)) (body_locals (bodies key) ys)
      callee w (Returned (ObjectValue f)) mid ->
    arguments_at actual (body_pool (bodies key)) (body_locals (bodies key) ys)
      args mid (Returned xs) ready ->
    ∀ out after, call m g ys w out after <-> call m f xs ready out after.
  Proof.
    intros Hsel [code Hcode] Hstmt Hf Hargs out after.
    rewrite (call_selected m _ _ _ _ Hsel) executed_python
      (frame_execution_source _ _ _ _ _ _ _ Hcode) Hstmt.
    rewrite (return_invoke _ _ _ _ _ _ _ _ _ _ Hf Hargs). split.
    - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out, after. split; first done. by destruct out.
  Qed.
End Mixed.
