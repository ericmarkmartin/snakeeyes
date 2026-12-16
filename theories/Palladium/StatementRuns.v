From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack
  Interop CallStack CallExecution Participants.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame FrameControl FrameSteps
  Phases PhaseRuns StageJob ManagerControl ManagerJobs ManagerStack ManagerStackRuns
  Segment InlineExpression StatementSlots WithTail WithTailRuns StatementRecovery StatementFinally StatementRaise Statements StatementCheck.

Definition expression_job State Id :=
  list Id -> list instruction -> sequential_job State (api_result Id Id).

Section Machine.
  Context {W Id : Type}.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.

  Section Service.
  Variable missing : inactive_service W Id.

  (* All control and operand indices come from the emitted code.
     This machine receives neither a name environment nor source
     expressions. It also runs without a static typing derivation. *)
  Fixpoint statement_job_with (s : handler_stack Id) (code : Stmt.code) : list Id ->
      sequential_job state (local_result Id Id Id) :=
    match code with
    | Stmt.Propagate => raise_job missing s
    | Stmt.Finish ops => λ xs, map_job (run s xs ops) (pair xs)
    | Stmt.Manage head old body next => λ xs,
        scope_job (jobs s) (statement_job_with s body) (statement_job_with s next) old (run s xs head) xs
    | Stmt.Handle body handler =>
        attempt_job (statement_job_with s body) (λ e, statement_job_with (push_frame (Some e) s) handler)
    | Stmt.Ensure mode body cleanup =>
        finally_job mode (statement_job_with s body)
          (λ prior, statement_job_with (exit_stack s prior) cleanup)
    end.
  End Service.
  Definition statement_job := statement_job_with inactive_unavailable.
End Machine.

Section Equivalence.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.
  Variable unused : handler_stack Id -> Id -> effect W Id Id.
  Hypothesis Hjobs : ∀ s, manager_effects (model s) (unused s) (jobs s).
  Hypothesis Hrun : ∀ s (names : list Name) result code xs w,
    length xs = length names -> object_code table names result = Some code ->
    job_effect (run s xs code) w None (statement_expression (api s) table names result xs w) pending.

  Theorem statement_exact_with missing s names (source : Stmt.statement Name) code xs w :
    length xs = length names -> check_statement table names source = Some code ->
    job_effect (statement_job_with jobs run missing s code xs) w None
      (evaluate_statement_with api model table missing s names source xs w) local_pending.
  Proof.
    revert s names code xs w. induction source as
      [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
       suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros s names code xs w.
    - intros Hlen Hcheck [ys out] σ.
      apply fmap_Some in Hcheck as (ops & Hcode & ->).
      cbn [statement_job_with]. rewrite map_finishes. split.
      + intros (a & Hr & [= -> ->]).
        apply (Hrun s names _ _ xs w Hlen Hcode) in Hr as (u & Hout & ->).
        by exists u.
      + intros (u & [He Hout] & ->). change (ys = xs) in He. subst ys.
        exists out. split; last done. apply (Hrun s names _ _ xs w Hlen Hcode). by exists u.
    - intros Hlen Hcheck. apply check_manager_statement in Hcheck as
        (header & body & follow & -> & Hh & Hb & Hn).
      apply (scoped_exact (model s) (unused s) _ _ _ (jobs s) _ _ (Hjobs s)).
      + intros v u. by apply IHbody; last done; simpl; rewrite Hlen.
      + intros ys u Hys. apply IHnext; last done. by rewrite Hys Hlen.
      + apply statement_layout_with.
      + by apply Hrun.
    - intros Hlen Hcheck. apply check_attempt in Hcheck as (body & recover & -> & Hb & Hr).
      apply attempt_exact; first by apply IHbody.
      intros ys e u Hrun'. apply IHhandler; last done.
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hrun'.
      by rewrite He Hlen.
    - intros Hlen Hcheck. apply check_finally in Hcheck as (body & cleanup & -> & Hb & Hc).
      rewrite evaluate_finally_with. apply finally_exact; first by apply IHbody.
      intros ys prior u Hwork. apply IHcleanup; last done.
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
      by rewrite He Hlen.
    - intros _ [= <-]. apply raise_exact.
  Qed.

  Theorem statement_exact s names (source : Stmt.statement Name) code xs w :
    length xs = length names -> check_statement table names source = Some code ->
    job_effect (statement_job jobs run s code xs) w None
      (evaluate_statement api model table s names source xs w) local_pending.
  Proof. apply statement_exact_with. Qed.
End Equivalence.

Section Stack.
  Context {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable inject : frame_code Id -> A.
  Variable table : pools Id.
  Definition statement_stack_with missing :=
    statement_job_with (λ t, manager_calls p t config (none_value config))
      (λ t xs, inline_job (p t) inject table (body_inputs xs)) missing s.
  Definition statement_stack := statement_stack_with inactive_unavailable.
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

  (* Keep the statement compiler independent of a particular
     interpreter for manager calls, including the truth operation. *)
  Theorem stack_statement_using
      (contexts : handler_stack Id -> context_model W Id Slot Id)
      (jobs : handler_stack Id -> manager_jobs (W * option Id) Id Id Id)
      (unused : handler_stack Id -> Id -> effect W Id Id)
      (Hjobs : ∀ t, manager_effects (contexts t) (unused t) (jobs t))
      (select : handler_stack Id -> Id -> list Id -> W -> destination F N)
      missing names (source : Stmt.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    check_parameters table names (length xs) source = Some code ->
    job_effect (statement_job_with jobs
      (λ t ys, inline_job (p t) (embed_code seg) table (body_inputs ys)) missing s code xs) w None
      (evaluate_statement_with actual contexts table missing s names source xs w) local_pending.
  Proof.
    intros Hr Hp Hcheck. apply parameters_valid in Hcheck as (_ & Hlen & Hchecked).
    apply (statement_exact_with actual contexts table _ _ _ Hjobs); try done.
    intros t ns result ops ys u Hys Hcode.
    destruct (object_code_valid _ _ _ _ ys Hys Hcode) as [Hargs [Hlower _]].
    rewrite (Hp t). by apply (inline_effect (select t) api python seg (native t) _ _ _ Hr).
  Qed.

  Theorem stack_statement_exact_at
      (select : handler_stack Id -> Id -> list Id -> W -> destination F N)
      missing names (source : Stmt.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed (select t) python (native t)) ->
    check_parameters table names (length xs) source = Some code ->
    job_effect (statement_stack_with p s config (embed_code seg) table missing code xs) w None
      (evaluate_statement_with actual model table missing s names source xs w) local_pending.
  Proof.
    apply (stack_statement_using model _ _
      (λ t, stack_manager_effects p t config (none_value config))).
  Qed.

  Theorem stack_statement_exact_with missing names (source : Stmt.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code ->
    job_effect (statement_stack_with p s config (embed_code seg) table missing code xs) w None
      (evaluate_statement_with actual model table missing s names source xs w) local_pending.
  Proof. apply (stack_statement_exact_at (λ _,choose)). Qed.

  Theorem stack_statement_exact names (source : Stmt.statement Name) code xs w :
    returns_from seg -> (∀ t, p t = mixed choose python (native t)) ->
    check_parameters table names (length xs) source = Some code ->
    job_effect (statement_stack p s config (embed_code seg) table code xs) w None
      (evaluate_statement actual model table s names source xs w) local_pending.
  Proof. apply stack_statement_exact_with. Qed.
End StackRuns.
