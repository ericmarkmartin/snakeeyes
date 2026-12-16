From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionFrame
  ExpressionExact FrameExact FrameControl FrameSteps ReturnInvoke ParticipantSum FrameMember.

Section Invocation.
  Context `{EqDecision Name} {W Id Frame L A B Native C K : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable host : participant W Id Id Frame A B.
  Variable member : participant_embedding (frame_participant api bodies) host.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  (* Summarize the callee and argument evaluations separately. If
     either raises, commit that prefix of effects and skip dispatch.
     Otherwise leave the final call relational, including divergence
     and any private state of the selected implementation. *)
  Theorem member_tail_call key g ys w callee args fn mid argv ready :
    choose g ys w = PythonFrame (member_label member key) ->
    is_Some (lower_frame (bodies key) ys) ->
    body_statement (bodies key) = Expr.Return (Expr.Call callee args) ->
    expression_at actual (body_pool (bodies key)) (body_locals (bodies key) ys)
      callee w (tagged_exit ObjectValue fn) mid ->
    (∀ f, fn = Returned f ->
      arguments_at actual (body_pool (bodies key)) (body_locals (bodies key) ys)
        args mid argv ready) ->
    ∀ out t, call m g ys w out t <->
      match fn with
      | Raised e => out = Raised e ∧ t = mid
      | Returned f =>
          match argv with
          | Raised e => out = Raised e ∧ t = ready
          | Returned xs => call m f xs ready out t
          end
      end.
  Proof.
    intros Hsel [code Hcode] Hstatement Hfn Hargs out after.
    rewrite (call_selected m _ _ _ _ Hsel)
      (executed_frame_member api bodies host member choose native).
    destruct fn as [f|e].
    - specialize (Hargs f eq_refl). destruct argv as [xs|e].
      + rewrite (frame_execution_source _ _ _ _ _ _ _ Hcode) Hstatement
          (return_invoke _ _ _ _ _ _ _ _ _ _ Hfn Hargs). split.
        * intros ([x|e] & t & Hrun & Hpost); destruct out; simpl in Hpost;
            destruct Hpost as [Heq Hstate]; simplify_eq; done.
        * intros Hrun. exists out, after. split; first done. by destruct out.
      + apply (exact_frame _ _ _ _ (Raised e)); first by eexists.
        rewrite Hstatement. by eapply argument_error.
    - apply (exact_frame _ _ _ _ (Raised e)); first by eexists.
      rewrite Hstatement. by apply callee_error.
  Qed.
End Invocation.
