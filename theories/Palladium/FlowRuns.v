From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionCompiler ExpressionFrame FrameControl FrameSteps
  Segment SegmentRuns SegmentEffect BlockControl ParticipantSum MemberRuns Flow FlowControl FlowCompiler.

Section Runs.
  Context `{EqDecision Name} {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Variable calls : positional W Id Id.
  Local Notation python := (flow_participant api boolean bodies).
  Local Notation actual := (replace_calls api calls).
  Local Notation run := (local_run python calls).
  Variable table : pools Id.
  Variable out : api_result Id Id.
  Variable after : W.
  Local Notation exit := (λ r t, r = tagged_exit ObjectValue out ∧ t = after).
  Local Notation next inputs path w := (run (begin_routes table inputs path) (w,None) out after).

  Lemma finish_route inputs path r w :
    run (FrameCode table inputs (Complete r),path) (w,pending r) out after <->
    match r, path with
    | Returned v, BindRoute _ tail => next (v :: inputs) tail w
    | Returned v, TestRoute _ yes no =>
        match branch_bit boolean v with
        | Some b => next inputs (select_arm b yes no) w
        | None => False
        end
    | _, _ => exit r w
    end.
  Proof.
    rewrite local_once. destruct r as [v|e], path as [c|c rest|c yes no].
    2: { split.
      - by intros (cmd & u & [[= ->] ->] & Hnext).
      - intros Hnext. exists (Continue (begin_routes table (v :: inputs) rest) None), w. done. }
    2: { split.
      - intros (cmd & u & (b & Hb & [= ->] & ->) & Hnext). by rewrite Hb.
      - destruct (branch_bit boolean v) as [b|] eqn:Hb; last done.
        intros Hnext. exists (Continue (begin_routes table inputs (select_arm b yes no)) None), w.
        split; last done. by exists b. }
    all: split.
    all: try by intros (cmd & u & (x & -> & [= -> _] & ->) & [-> ->]).
    all: intros [Hr ->]; exists (Respond out), after; split; last done;
      exists out; split; first done; by destruct out; inversion Hr.
  Qed.

  Lemma route_head_run inputs path w post :
    (∀ r t, run (FrameCode table inputs (Complete r),path) (t,pending r) out after <->
      post r t) ->
    (next inputs path w <->
      stack_return actual table inputs Possible (route_head path) [] w post).
  Proof.
    intros H. rewrite (segment_run api python (flow_segment api boolean bodies path)
      calls table inputs out after [] (route_head path) w) !segment_possible.
    split; intros (r & t & Hrun & Hrest); exists r,t; split; [done|by apply H|done|by apply H].
  Qed.

  Theorem local_routes program inputs w :
    next inputs program w <-> run_routes actual boolean table Possible program inputs w exit.
  Proof.
    induction program as [c|c rest IH|c yes IHy no IHn] in inputs,w |- *;
      cbn [run_routes]; apply route_head_run; intros r t; rewrite finish_route.
    - by destruct r.
    - destruct r; [by apply IH|done].
    - destruct r as [v|e]; last done.
      destruct (branch_bit boolean v) as [[|]|]; [by apply IHy|by apply IHn|done].
  Qed.
End Runs.

Definition flow_execution `{EqDecision Name} {W Id} (b : Flow.routine Name Id)
    (api : expression_runtime W Id) boolean xs : effect W Id Id :=
  λ w out after, is_Some (lower_routine b xs) ∧ evaluate_routine api boolean Possible b xs w
    (λ r t, r = tagged_exit ObjectValue out ∧ t = after).

Section Entry.
  Context `{EqDecision Name} {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Local Notation python := (flow_participant api boolean bodies).

  Theorem local_flow_entry calls key f xs w out t :
    local_entry python calls key f xs w out t <->
      flow_execution (bodies key) (replace_calls api calls) boolean xs w out t.
  Proof.
    rewrite /local_entry /flow_execution. cbn [launch flow_participant].
    destruct (lower_routine (bodies key) xs) as [path|] eqn:H.
    - rewrite (start_routes _ _ _ H) local_routes (compile_routine _ _ _ _ _ _ _ _ H).
      split; last by intros [_ ?]. intros Hr. split; last done. by exists path.
    - split; last by intros [[path Hsome] _].
      rewrite local_once. intros (cmd & u & Hmove & _).
      exfalso. exact (flow_rejected api boolean _ _ _ _ _ H Hmove).
  Qed.

  Context {Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).

  Theorem executed_flow key f xs w out t :
    enter m (PythonFrame key) f xs w out t <->
      flow_execution (bodies key) (replace_calls api (call m)) boolean xs w out t.
  Proof.
    rewrite -(local_flow_entry (call m) key f). apply (executed_member p (python_member choose python native)).
  Qed.
End Entry.
