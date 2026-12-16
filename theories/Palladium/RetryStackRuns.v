From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects RetryOnce Interop CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns SequentialRuns SequentialRetry
  SequentialRetryRuns.

Section Runs.
  Context {W Id E Frame Native C K : Type}.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation inner := (stack_sequence p).
  Local Notation finish := CallStack.Finished.

  Lemma stack_completion n q σ r τ :
    (∀ x, q = finish x -> σ.2 = pending x) ->
    completes_in inner n q σ r τ -> τ.2 = pending r.
  Proof.
    induction n as [|n IH] in q, σ |- *; intros Hready Hrun.
    - inversion Hrun; subst. by apply Hready.
    - apply completes_more in Hrun as (next & υ & Hmove & Htail).
      eapply IH; last exact Htail. intros x Hfinish.
      change (stack_step p q σ next υ) in Hmove.
      inversion Hmove; subst; try discriminate.
      + by destruct act.
      + cbn. congruence.
  Qed.

  Variable f : Id.
  Variable xs : list Id.
  Variable release : E -> W -> W -> Prop.
  Local Notation start := (Dispatching f xs []).
  Local Notation machine := (retry_sequence inner start release).

  Definition retried_stack w out u :=
    ∃ n, completes_in machine n (start_retry inner start) (w,None) out (u,pending out).

  Lemma stack_attempt_indicator n w r u err :
    completes_in inner n start (w,None) r (u,err) -> err = pending r.
  Proof.
    intros Hrun. exact (stack_completion n start (w,None) r (u,err) ltac:(intros x; discriminate) Hrun).
  Qed.

  (* No hypothesis about termination of calls or cleanup. The retry
     relation characterizes completed runs in both directions. *)
  Theorem retried_stack_exact w out u :
    retried_stack w out u <->
    retry_once (call (stack_semantics p) f xs) release w out u.
  Proof.
    rewrite /retried_stack (retry_complete inner start release stack_attempt_indicator).
    change (retry_once (λ v r t, stack_terminates p start (v,None) r t) release w out u <->
      retry_once (call (stack_semantics p) f xs) release w out u).
    unfold retry_once, recovered_state. by setoid_rewrite call_termination.
  Qed.
End Runs.
