From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack
  Interop CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame FrameControl FrameSteps
  Phases PhaseRuns StageJob ManagerControl ManagerJobs ManagerStack ManagerStackRuns
  Segment InlineExpression StatementSlots WithTail WithTailRuns StatementRecovery StatementFinally StatementRaise Statements StatementCheck.

From SnakeEyes.Palladium Require Import StatementRuns CatchDecision CatchSource CatchRuns.

Section Stack.
  Context {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable inject : frame_code Id -> A.
  Variable table : pools Id.
  Definition catch_stack missing policy :=
    try_job (λ t, manager_calls p t config (none_value config))
      (λ t xs, inline_job (p t) inject table (body_inputs xs)) missing policy s.
End Stack.

Section StackRuns.
  Context `{EqDecision Name} {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable choose : Id -> list Id -> W -> destination F N.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id F A B.
  Variable seg : segment api python.
  Variable native : handler_stack Id -> participant W Id Id (option N) C K.
  Variable table : pools Id.
  Local Notation actual := (λ t, replace_calls api (call (stack_semantics (p t)))).
  Local Notation model := (λ t, stack_context p t config).

  Theorem stack_try_exact_at
      (select : handler_stack Id -> Id -> list Id -> W -> destination F N)
      missing policy names (source : Catch.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    check_try table names (length xs) source = Some code ->
    job_effect (catch_stack p s config (embed_code seg) table missing policy code xs) w None
      (try_effect actual model table missing policy s names source xs w) local_pending.
  Proof.
    intros Hr Hp Hcheck.
    apply (try_exact actual model table _ _ _
      (λ t, stack_manager_effects p t config (none_value config))); try done.
    intros t ns result ops ys u Hys Hcode.
    destruct (object_code_valid _ _ _ _ ys Hys Hcode) as [Hargs [Hlower _]].
    rewrite (Hp t). by apply (inline_effect (select t) api python seg (native t) _ _ _ Hr).
  Qed.

  Theorem stack_try_exact missing policy names (source : Catch.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_try table names (length xs) source = Some code ->
    job_effect (catch_stack p s config (embed_code seg) table missing policy code xs) w None
      (try_effect actual model table missing policy s names source xs w) local_pending.
  Proof. apply (stack_try_exact_at (λ _,choose)). Qed.
End StackRuns.
