From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace CallStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  FrameControl FrameSteps.

(* A local step that is both possible and determined. The call rule
   determines the request only. It leaves every callee effect open. *)
Section Exact.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.

  Definition frame_exact c σ act u :=
    step_frame api c σ act u ∧ ∀ cmd v, step_frame api c σ cmd v -> cmd = act ∧ v = u.

  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Local Notation frame := (FrameCode table inputs).

  Lemma frame_operation_at stack op code w r u :
    at_invocation (Evaluating stack (op :: code)) = false ->
    effect_at (instruction_effect api table inputs op stack) w r u ->
    frame_exact (frame (Evaluating stack (op :: code))) (w,None)
      (Continue (frame (expression_next stack op code r)) (pending r)) u.
  Proof.
    intros Hplain Hact. split.
    - apply FrameContinue; first done. apply InvokeStep. by apply Hact.
    - intros cmd v H. apply ordinary_frame in H as (q & err & Hstep & ->); last done.
      apply invoke_step in Hstep as (out & after & Hrun & -> & Heq).
      apply Hact in Hrun as [-> ->]. by injection Heq as -> ->.
  Qed.

  Lemma frame_load_at op v stack code w :
    arity op = 0 -> perform api table inputs op [] = succeed v ->
    frame_exact (frame (Evaluating stack (op :: code))) (w,None)
      (Continue (frame (Evaluating (v :: stack) code)) None) w.
  Proof.
    intros Hlen Hread.
    have Hact : effect_at (instruction_effect api table inputs op stack) w (Returned v) w.
    { rewrite /instruction_effect Hlen /= Hread. by intros. }
    have Hplain : at_invocation (Evaluating stack (op :: code)) = false by destruct op.
    have H := frame_operation_at _ _ code _ _ _ Hplain Hact.
    by rewrite /expression_next Hlen in H.
  Qed.

  Lemma frame_return_at v w :
    frame_exact (frame (Evaluating [v] [])) (w,None)
      (Continue (frame (Complete (Returned v))) None) w.
  Proof.
    split; first by apply FrameContinue; [done|apply ReturnStep].
    intros cmd u H. apply ordinary_frame in H as (q & err & Hstep & ->); last done.
    by inversion Hstep.
  Qed.

  Lemma frame_request_at f xs stack code w :
    frame_exact (frame (Evaluating (request_operands f xs stack) (InvokeObject (length xs) :: code)))
      (w,None) (Request f xs (FrameSave table inputs stack code)) w.
  Proof.
    split; first apply FrameRequest. intros cmd v. apply request_unique.
  Qed.

  Lemma frame_answer_at r w :
    frame_exact (frame (Complete (tagged_exit ObjectValue r))) (w,pending r) (Respond r) w.
  Proof.
    split; first apply FrameRespond. intros cmd v. apply respond_unique.
  Qed.
End Exact.
