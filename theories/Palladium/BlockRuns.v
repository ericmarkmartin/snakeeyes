From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants
  CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionCompiler ExpressionFrame FrameControl FrameSteps Segment
  SegmentRuns SegmentEffect Block BlockCompiler BlockControl.

Section Runs.
  Context `{EqDecision Name} {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable calls : positional W Id Id.
  Local Notation python := (block_participant api bodies).
  Local Notation actual := (replace_calls api calls).
  Local Notation run := (local_run python calls).
  Variable table : pools Id.
  Variable out : api_result Id Id.
  Variable after : W.
  Local Notation exit := (λ r t, r = tagged_exit ObjectValue out ∧ t = after).

  Lemma segment_completed inputs tail r t :
    run (FrameCode table inputs (Complete r),tail) (t,pending r) out after <->
    match r, tail with
    | Returned v, Some rest => run (begin_segments table (v :: inputs) rest) (t,None) out after
    | _, _ => exit r t
    end.
  Proof.
    rewrite local_once. destruct r as [v|e], tail as [rest|].
    { split.
      + by intros (cmd & u & [[= ->] ->] & Hnext).
      + intros Hnext. exists (Continue (begin_segments table (v :: inputs) rest) None), t.
        done. }
    all: split.
    all: try by intros (cmd & u & (x & -> & [= -> _] & ->) & [-> ->]).
    all: intros [Hr ->]; exists (Respond out), after; split; last done;
      exists out; split; first done; by destruct out; inversion Hr.
  Qed.

  Theorem local_segments program inputs w :
    run (begin_segments table inputs program) (w,None) out after <->
      run_segments actual table Possible program inputs w exit.
  Proof.
    induction program as [code|code rest IH] in inputs,w |- *.
    - rewrite (segment_run api python (block_segment api bodies None)
        calls table inputs out after [] code w).
      cbn [run_segments]. rewrite !segment_possible.
      split; intros (r & t & Hrun & Hnext); exists r, t; split; [done| |done|].
      + apply segment_completed in Hnext. by destruct r.
      + apply segment_completed. by destruct r.
    - rewrite (segment_run api python (block_segment api bodies (Some rest))
        calls table inputs out after [] code w).
      cbn [run_segments]. rewrite !segment_possible.
      split.
      + intros (r & t & Hrun & Hnext). exists r, t. split; first done.
        apply segment_completed in Hnext. by destruct r; first apply IH.
      + intros (r & t & Hrun & Hnext). exists r, t. split; first done.
        apply segment_completed. by destruct r; first apply IH.
  Qed.
End Runs.

Definition block_execution `{EqDecision Name} {W Id} (b : local_block Name Id)
    (api : expression_runtime W Id) xs : effect W Id Id :=
  λ w out after, is_Some (lower_block b xs) ∧ evaluate_block api Possible b xs w
    (λ r t, r = tagged_exit ObjectValue out ∧ t = after).

Section Entry.
  Context `{EqDecision Name} {W Id Frame : Type}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Local Notation python := (block_participant api bodies).

  Theorem local_block_entry calls key f xs w out after :
    local_entry python calls key f xs w out after <->
      block_execution (bodies key) (replace_calls api calls) xs w out after.
  Proof.
    rewrite /local_entry /block_execution.
    cbn [launch block_participant].
    destruct (lower_block (bodies key) xs) as [program|] eqn:H.
    - rewrite (block_lowered _ _ _ H) local_segments
        (compile_block _ _ _ _ _ _ _ H). split; last by intros [_ ?].
      intros Hr. split; last done. by exists program.
    - split; last by intros [[program Hsome] _].
      rewrite local_once. intros (cmd & t & Hmove & _).
      exfalso. exact (block_rejected api _ _ _ _ _ H Hmove).
  Qed.

  Context {Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  (* An actual call to a Python block suspends its caller, executes
     the selected bodies of any nested calls, and then resumes. *)
  Theorem executed_block key f xs w out after :
    enter m (PythonFrame key) f xs w out after <->
      block_execution (bodies key) actual xs w out after.
  Proof.
    rewrite -(local_block_entry (call m) key f). split.
    - refine (body_induction choose python native (call m) _
        (inl (start_block (bodies key) xs)) (w,None) out after).
      intros. by apply completed_fixpoint.
    - refine (local_body_sound choose python native (call m) _
        (inl (start_block (bodies key) xs)) (w,None) out after).
      by intros.
  Qed.
End Entry.
