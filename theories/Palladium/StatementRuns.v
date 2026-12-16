From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack
  Interop CallStack CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionFrame FrameControl FrameSteps
  Phases PhaseRuns StageJob ManagerControl ManagerJobs ManagerStack ManagerStackRuns
  Segment InlineExpression StatementSlots WithTail WithTailRuns Statements StatementCheck.

Definition expression_job State Id :=
  list Id -> list instruction -> sequential_job State (api_result Id Id).

Section Machine.
  Context {State Id : Type}.
  Variable jobs : manager_jobs State Id Id Id.
  Variable run : expression_job State Id.

  (* All control and operand indices come from the emitted code.
     This machine receives neither a name environment nor source
     expressions. It also runs without a static typing derivation. *)
  Fixpoint statement_job (code : Stmt.code) : list Id ->
      sequential_job State (local_result Id Id Id) :=
    match code with
    | Stmt.Finish ops => λ xs, map_job (run xs ops) (pair xs)
    | Stmt.Manage head old body next => λ xs,
        scope_job jobs (statement_job body) (statement_job next) old (run xs head) xs
    end.
End Machine.

Section Equivalence.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable model : context_model W Id Slot Id.
  Variable table : pools Id.
  Local Notation state := (W * option Id)%type.
  Variable jobs : manager_jobs state Id Id Id.
  Variable run : expression_job state Id.
  Variable unused : Id -> effect W Id Id.
  Hypothesis Hjobs : manager_effects model unused jobs.
  Hypothesis Hrun : ∀ (names : list Name) result code xs w,
    length xs = length names -> object_code table names result = Some code ->
    job_effect (run xs code) w None (statement_expression api table names result xs w) pending.

  Theorem statement_exact names (source : Stmt.statement Name) code xs w :
    length xs = length names -> check_statement table names source = Some code ->
    job_effect (statement_job jobs run code xs) w None
      (evaluate_statement api model table names source xs w) local_pending.
  Proof.
    induction source as [result|operand name suite IHbody next IHnext] in names,code,xs,w |- *.
    - intros Hlen Hcheck [ys out] σ.
      apply fmap_Some in Hcheck as (ops & Hcode & ->).
      cbn [statement_job]. rewrite map_finishes. split.
      + intros (a & Hr & [= -> ->]).
        apply (Hrun names _ _ xs w Hlen Hcode) in Hr as (u & Hout & ->).
        by exists u.
      + intros (u & [He Hout] & ->). change (ys = xs) in He. subst ys.
        exists out. split; last done. apply (Hrun names _ _ xs w Hlen Hcode). by exists u.
    - intros Hlen Hcheck. apply check_manager_statement in Hcheck as
        (header & body & follow & -> & Hh & Hb & Hn).
      apply (scoped_exact model unused _ _ _ jobs _ _ Hjobs).
      + intros v u. by apply IHbody; last done; simpl; rewrite Hlen.
      + intros ys u Hys. apply IHnext; last done. by rewrite Hys Hlen.
      + apply statement_layout.
      + by apply Hrun.
  Qed.
End Equivalence.

Section Stack.
  Context `{EqDecision Name} {W Slot F N A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id F N (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable inject : frame_code Id -> A.
  Variable table : pools Id.
  Definition statement_stack :=
    statement_job (manager_calls p s config (none_value config))
      (λ xs, inline_job (p s) inject table (body_inputs xs)).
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
  Variable native : participant W Id Id (option N) C K.
  Variable table : pools Id.
  Local Notation actual := (replace_calls api (call (stack_semantics (p s)))).
  Local Notation model := (stack_context p s config).

  Theorem stack_statement_exact names (source : Stmt.statement Name) code xs w :
    returns_from seg -> p s = mixed choose python native ->
    check_parameters table names (length xs) source = Some code ->
    job_effect (statement_stack p s config (embed_code seg) table code xs) w None
      (evaluate_statement actual model table names source xs w) local_pending.
  Proof.
    intros Hr Hp Hcheck. apply parameters_valid in Hcheck as (_ & Hlen & Hchecked).
    apply (statement_exact actual model table _ _ _
      (stack_manager_effects p s config (none_value config))); try done.
    intros ns result ops ys u Hys Hcode.
    destruct (object_code_valid _ _ _ _ ys Hys Hcode) as [Hargs [Hlower _]].
    rewrite Hp. by apply (inline_effect choose api python seg native _ _ _ Hr).
  Qed.
End StackRuns.
