From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution
  Participants OpenExecution.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionEffects
  ExpressionLower ExpressionRuns ExpressionFrame FrameControl FrameSteps Segment SegmentRuns
  SegmentEffect Block BlockControl ParticipantSum MemberRuns StackWP StackRuns RetryStackRuns
  Phases PhaseRuns ManagerJobs WithSource.

(* An enclosing language can either save the answer of an expression
   or return it. Here the enclosing job receives the answer. This
   extra condition excludes segments with a remaining initializer. *)
Definition returns_from {W Id Frame A B} {api : expression_runtime W Id}
    {python : participant W Id Id Frame A B} (seg : segment api python) :=
  ∀ table inputs r σ act t,
    move python (embed_code seg (FrameCode table inputs (Complete r))) σ act t <->
    responds r σ act t.

Lemma frame_returns `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    (bodies : Frame -> expression_body Name Id) :
  returns_from (single_segment api bodies).
Proof. intros table inputs r σ act t. apply respond_frame. Qed.

Lemma block_returns `{EqDecision Name} {W Id Frame} (api : expression_runtime W Id)
    (bodies : Frame -> local_block Name Id) :
  returns_from (block_segment api bodies None).
Proof. intros table inputs [] σ act t; done. Qed.

(* Start in the current Python code instead of dispatching a fresh
   callable. Requests inside the expression still use the same mixed
   stack, including arbitrary reentry through registered methods. *)
Definition inline_job {W Id Frame Native A C K}
    (p : procedures W Id Id Frame Native (A + C) K) (inject : frame_code Id -> A)
    table inputs code :=
  Job (stack_sequence p) (Executing (inl (inject (FrameCode table inputs (Evaluating [] code)))) []).

Section Execution.
  Context {W Id Frame Native A B C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose python native).
  Local Notation calls := (call (stack_semantics p)).
  Local Notation actual := (replace_calls api calls).
  Variable table : pools Id.
  Variable inputs : list (datum Id).
  Variable code : list instruction.
  Local Notation frame q := (embed_code seg (FrameCode table inputs q)).
  Local Notation start := (frame (Evaluating [] code)).
  Local Notation begin := (Executing (inl start) []).
  Local Notation job := (inline_job p (embed_code seg) table inputs code).
  Hypothesis Hreturn : returns_from seg.

  Lemma inline_complete r t out after :
    local_run python calls (frame (Complete r)) (t,pending r) out after <->
    r = tagged_exit ObjectValue out ∧ t = after.
  Proof.
    rewrite local_once. split.
    - intros (cmd & u & Hstep & Hnext).
      apply Hreturn in Hstep as (a & -> & [= -> _] & ->). by destruct Hnext as [-> ->].
    - intros [-> ->]. exists (Respond out),after. split; last done.
      apply Hreturn. exists out. by destruct out.
  Qed.

  Lemma inline_steps w r u :
    stack_terminates p begin (w,None) r u <->
    segment_effect actual table inputs code w (tagged_exit ObjectValue r) u.
  Proof.
    have Hpart : body_run p (inl start) (w,None) r u <->
        local_run python calls start (w,None) r u.
    { rewrite program_local. apply (member_runs (python_member choose python native)). }
    have Hbegin : stack_terminates p begin (w,None) r u <->
        body_run p (inl start) (w,None) r u.
    { rewrite stack_termination. split.
      - by intros (reply & after & H & -> & ->).
      - intros H. by exists r,u. }
    rewrite Hbegin Hpart (segment_run api python seg) segment_possible. split.
    - intros (out & after & Hrun & Hend). by apply inline_complete in Hend as [-> ->].
    - intros Hrun. exists (tagged_exit ObjectValue r),u. split; first done.
      by apply inline_complete.
  Qed.

  (* Only the final answer must be an object. The operand stack
     supports scalar intermediates and ordinary boxing operations. *)
  Theorem inline_effect `{EqDecision Label} (locals : list (Label * datum Id)) stmt w :
    locals.*2 = inputs ->
    lower_return (frame_layout table locals) stmt = Some code ->
    job_effect job w None (object_expression actual table locals stmt w) pending.
  Proof.
    intros Hinputs Hcode r [u err].
    have Hresult : stack_terminates p begin (w,None) r u <->
        object_expression actual table locals stmt w r u.
    { rewrite inline_steps /object_expression (lower_return_possible _ _ _ _ _ Hcode) Hinputs.
      by destruct r. }
    split.
    - intros [n Hrun].
      have He : err = pending r :=
        stack_completion p n begin (w,None) r (u,err) ltac:(intros; discriminate) Hrun.
      subst err. exists u. split; last done. apply Hresult. by exists n.
    - intros (v & Hrun & [= -> ->]). by apply Hresult.
  Qed.
End Execution.
