From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionFrame ExpressionExact FrameSteps FrameExact Flow FlowControl FlowRuns.

Section Source.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.

  Definition script_at locals path w r t :=
    ∀ mode post, evaluate_flow (Name:=Name) api boolean table mode path locals w post <-> post r t.

  Lemma finish_at locals e w r t :
    expression_at api table locals e w r t ->
    script_at locals (Flow.Finish (Expr.Return e)) w r t.
  Proof. intros H mode post. by apply exact_return. Qed.

  Lemma save_at locals x e tail w v u r t :
    expression_at api table locals e w (Returned v) u ->
    script_at ((x,v) :: locals) tail u r t ->
    script_at locals (Flow.Save x e tail) w r t.
  Proof.
    intros He Htail mode post. cbn [evaluate_flow]. rewrite He /dispatch_exit.
    apply Htail.
  Qed.

  Lemma decide_at locals e yes no w v u bit r t :
    expression_at api table locals e w (Returned v) u -> branch_bit boolean v = Some bit ->
    script_at locals (select_arm bit yes no) u r t ->
    script_at locals (Flow.Decide e yes no) w r t.
  Proof.
    intros He Hbit Htail mode post. cbn [evaluate_flow]. rewrite He /dispatch_exit Hbit.
    destruct bit; apply Htail.
  Qed.

  Lemma script_raises locals e w err t :
    expression_at api table locals e w (Raised err) t ->
    (∀ x tail, script_at locals (Flow.Save x e tail) w (Raised err) t) ∧
    (∀ yes no, script_at locals (Flow.Decide e yes no) w (Raised err) t).
  Proof. intros H. split; intros a b mode post; cbn [evaluate_flow]; by rewrite H. Qed.
End Source.

Section Calls.
  Context `{EqDecision Name} {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation program := (mixed choose (flow_participant api boolean bodies) native).
  Local Notation calls := (call (stack_semantics program)).
  Local Notation effective := (replace_calls api calls).

  Lemma flow_invoked key f xs w r u :
    choose f xs w = PythonFrame key ->
    (calls f xs w r u <-> flow_execution (bodies key) effective boolean xs w r u).
  Proof. intros H. rewrite (call_selected (stack_semantics program) _ _ _ _ H). apply executed_flow. Qed.

  Theorem exact_script_call key f xs w r u :
    choose f xs w = PythonFrame key ->
    is_Some (lower_routine (bodies key) xs) ->
    script_at effective boolean (Flow.table (bodies key))
      (body_locals (Flow.header (bodies key)) xs) (Flow.entry (bodies key))
      w (tagged_exit ObjectValue r) u ->
    effect_at (calls f xs) w r u.
  Proof.
    intros Hsel Hlower Hscript out t. rewrite (flow_invoked _ _ _ _ _ _ Hsel).
    rewrite /flow_execution /evaluate_routine Hscript. destruct r,out; simpl; naive_solver.
  Qed.
End Calls.
