From stdpp Require Import countable.
From iris.program_logic Require Import language.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack CallExecution
  ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import StackWP StackRuns RetryStackRuns
  SequentialRuns Phases PhaseRuns PrimitiveJob ManagerControl ManagerJobs ManagerRuns ManagerStack.

Lemma call_job_effect {W Id E Frame Native C K}
    (p : procedures W Id E Frame Native C K) f xs w :
  job_effect (Job (stack_sequence p) (Dispatching f xs []))
    w None (call (stack_semantics p) f xs w) pending.
Proof.
  intros r [u err]. split.
  - intros [n Hrun]. have Herr := stack_attempt_indicator p f xs n w r u err Hrun. subst err.
    exists u. split; last done. apply call_termination. by exists n.
  - intros (v & Hrun & [= -> ->]). by apply call_termination in Hrun.
Qed.

Lemma primitive_effect {W A E} (op : effect W A E) w :
  job_effect (primitive_job (perform_effect op)) w None (op w) pending.
Proof.
  intros r [u err]. rewrite primitive_run /perform_effect /=.
  split; [intros (_ & Hp & ->); by exists u|by intros (v & Hp & [= -> ->])].
Qed.

Section Stack.
  Context {W Slot Frame Native C K : Type} `{Countable Id}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation args := (exit_parameters (none_value config)).
  Local Notation body := (stack_block p s block).

  Lemma exit_job_effect f r w :
    job_effect (invoke_exit_job p s config f r) w (pending r)
      (invoke_exit model f (exit_args model w r) w) pending.
  Proof.
    intros out τ. rewrite /invoke_exit_job setup_run.
    have Hscope : in_handler s (exit_args model w r) = exit_stack s r by destruct r.
    cbn [invoke_exit stack_context]. rewrite Hscope.
    rewrite -(call_job_effect (p (exit_stack s r)) f (args (exit_args model w r)) w out τ).
    split.
    - intros (xs & u & n & (_ & -> & ->) & Hrun). by exists n.
    - intros [n Hrun]. exists (args (exit_args model w r)),(w,None),n. done.
  Qed.

  Lemma stack_manager_effects : manager_effects model body jobs.
  Proof.
    constructor.
    - intros. apply primitive_effect.
    - intros x w err [] [u flag]. cbn [release_job manager_calls].
      rewrite primitive_run /=. split; [intros ->; by exists w|by intros (v & -> & ->)].
    - intros. apply call_job_effect.
    - intros. apply call_job_effect.
    - intros. apply exit_job_effect.
    - intros. apply primitive_effect.
    - intros f e v w err [] [u flag]. cbn [restore_job manager_calls].
      rewrite primitive_run /do_restore /=. split.
      + intros [_ ->]. by exists w.
      + by intros (z & -> & ->).
  Qed.

  Theorem stack_manager_exact x w :
    job_effect (manager_program jobs x) w None (with_context model body x w) pending.
  Proof.
    by apply (manager_equivalent model body jobs stack_manager_effects).
  Qed.
End Stack.
