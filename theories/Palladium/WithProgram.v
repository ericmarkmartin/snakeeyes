From Stdlib Require Import ssreflect.
From stdpp Require Import countable list.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack
  Interop CallStack CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionLower
  ExpressionFrame FrameControl FrameSteps Segment Phases ManagerControl ManagerJobs ManagerRuns
  ManagerStack ManagerStackRuns WithSource WithCheck InlineExpression ChainJob.

Section Update.
  Context {State Id A E : Type}.
  Variable jobs : manager_jobs State Id A E.
  Variable run : Id -> sequential_job State (api_result A E).

  Definition replace_suite := ManagerJobs (lookup_job jobs) (release_job jobs)
    (enter_job jobs) run (exit_job jobs) (verdict_job jobs) (restore_job jobs).
End Update.

Section Jobs.
  Context {W Slot Frame Native A C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native (A + C) K.
  Variable inject : frame_code Id -> A.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable table : pools Id.
  Variable xs : list Id.
  Variable code : with_code.
  Local Notation inline := (inline_job (p s) inject table).

  Definition with_header := inline (body_inputs xs) (acquire_code code).
  Definition with_body v := inline (body_inputs (v :: xs)) (suite_code code).

  (* No callable in the globals table stands for the suite. All
     operations except the suite reuse the manager protocol. *)
  Definition with_jobs := replace_suite (manager_calls p s config (none_value config)) with_body.
  Definition with_program := chain_job with_header (manager_program with_jobs).

  Lemma suite_effects body :
    (∀ v w, job_effect (with_body v) w None (body v w) pending) ->
    manager_effects (stack_context p s config) body with_jobs.
  Proof.
    intros Hbody.
    destruct (stack_manager_effects p s config (none_value config)).
    by constructor.
  Qed.
End Jobs.

Section Lowering.
  Context `{EqDecision Name} {W Slot Frame Native A B C K : Type} `{Countable Id}.
  Variable p : handler_stack Id ->
    procedures W Id Id Frame Native (A + C) (B + K).
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable python : participant W Id Id Frame A B.
  Variable seg : segment api python.
  Variable native : participant W Id Id (option Native) C K.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Variable code : with_code.
  Local Notation table := (body_pool (suite source)).
  Local Notation actual := (replace_calls api (call (stack_semantics (p s)))).
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (with_jobs p (embed_code seg) s config table xs code).

  (* The embedded source uses the very calls that the implementation
     executes. This equivalence is about finite completions. Safety
     additionally needs the caller's resource and service proofs. *)
  Theorem with_program_exact w :
    returns_from seg -> p s = mixed choose python native ->
    emit_with source (length xs) = Some code ->
    job_effect (with_program p (embed_code seg) s config table xs code) w None
      (evaluate_with actual source xs model w) pending.
  Proof.
    intros Hr Hp Hcode.
    apply emit_with_valid in Hcode as (_ & _ & Hinputs & Hheader & Hbody).
    apply (chain_job_effect (acquire_expression actual source xs)
      (with_context model (suite_expression actual source xs))).
    - rewrite /with_header /acquire_expression Hp.
      by apply (inline_effect choose api python seg native _ _ _ Hr).
    - intros x u. apply (manager_equivalent model (suite_expression actual source xs) jobs).
      apply suite_effects. intros v z. rewrite /with_body /suite_expression Hp.
      apply (inline_effect choose api python seg native _ _ _ Hr); last exact Hbody.
      by change (ObjectValue v :: (body_locals (suite source) xs).*2 = body_inputs (v :: xs));
        rewrite Hinputs.
  Qed.
End Lowering.
