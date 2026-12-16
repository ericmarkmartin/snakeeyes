From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Exception.
From SnakeEyes.Palladium Require Import Lockstep SequentialEmbedding.

(* A one-shot handler around a sequential machine. Both attempts
   execute the same code. The second attempt starts in the state left
   by cleanup and its exception escapes directly. *)
Inductive retry_control (T A E : Type) :=
  | ProtectedAttempt (first : bool) (current : T)
  | ClearAttempt
  | RetryDone (result : api_result A E).
Arguments ProtectedAttempt {T A E} _ _.
Arguments ClearAttempt {T A E}.
Arguments RetryDone {T A E} _.

Section Control.
  Context {T W A E : Type}.
  Variable inner : sequential T (api_result A E) (W * option E).
  Variable start : T.
  Variable release : E -> W -> W -> Prop.
  Local Notation term := (retry_control T A E).
  Local Notation state := (W * option E)%type.
  Local Notation result := (api_result A E).

  Definition finish_attempt (first : bool) (r : result) : term :=
    match first, r with
    | true, Raised _ => ClearAttempt
    | _, _ => RetryDone r
    end.
  Definition run_attempt (first : bool) (q : T) : term :=
    match result_of inner q with
    | None => ProtectedAttempt first q
    | Some r => finish_attempt first r
    end.
  Definition retry_completed (q : term) :=
    match q with RetryDone r => Some r | _ => None end.

  Inductive retry_advance : term -> state -> term -> state -> Prop :=
    | StepAttempt first p σ q τ :
        advance inner p σ q τ ->
        retry_advance (ProtectedAttempt first p) σ (run_attempt first q) τ
    | StepClear err w u :
        clear_effect release err w u ->
        retry_advance ClearAttempt (w,err) (run_attempt false start) (u,None).

  Lemma retry_laws : LanguageMixin RetryDone retry_completed (quiet retry_advance).
  Proof.
    constructor; first done.
    - intros [first p| |r] v Hv; try done. by injection Hv as ->.
    - intros a σ κ b τ forks (_ & _ & Hmove). by destruct Hmove.
  Qed.

  Definition retry_sequence := Sequential RetryDone retry_completed retry_advance retry_laws.
  Definition retry_language := sequential_language retry_sequence.
  Definition start_retry := run_attempt true start.

  Lemma attempt_end first out :
    run_attempt first (result_term inner out) = finish_attempt first out.
  Proof.
    have Hval : result_of inner (result_term inner out) = Some out :=
      to_of_val (Λ:=sequential_language inner) out.
    by rewrite /run_attempt Hval.
  Qed.

  Lemma attempt_context first :
    sequential_context inner retry_sequence (run_attempt first).
  Proof.
    constructor.
    - intros p H. by rewrite /run_attempt H.
    - intros p σ q τ Hstep. have Hactive : result_of inner p = None.
      { eapply (val_stuck (Λ:=sequential_language inner) p σ [] q τ []). done. }
      rewrite /run_attempt Hactive. by apply StepAttempt.
    - intros p σ d τ Hactive Hmove. rewrite /run_attempt Hactive in Hmove.
      change (retry_advance (ProtectedAttempt first p) σ d τ) in Hmove.
      inversion Hmove; subst. by eexists.
  Qed.
End Control.
