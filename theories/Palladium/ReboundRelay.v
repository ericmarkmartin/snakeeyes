From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace ExceptionStack
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import StackProgram StackRuns Phases PhaseRuns StatementSlots
  WithTailRuns JobFrame JobFrameRuns StatementFrame CatchHeap CatchProgram ReboundProgram
  ReboundTrace ReboundSafety.

Local Open Scope nat_scope.

(* The outer registry admits a zero-argument Python closure and
   a unary native relay. The closure's own table selects the two
   Python methods and Echo. Both levels share one runtime world. *)
Definition outer_route {W} (f : nat) (xs : list nat) (_ : W) : destination unit callback :=
  if bool_decide (f = 49 ∧ xs = []) then PythonFrame tt else
  if bool_decide (f = 50 ∧ length xs = 1) then NativeEntry Relay else OtherEntry.

Lemma outer_unary {W} f xs (w : W) k : outer_route f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  unfold outer_route. repeat case_bool_decide; try discriminate. intros _.
  destruct xs as [|x [|y ys]]; simpl in *; eauto; naive_solver.
Qed.

Definition closure_inputs (_ : unit) (_ : nat) (_ : list nat) := rebound_args.
Definition closure_fixed (_ : nat) := [rebound_id].
Definition closure_scope (_ : nat) (_ : list nat) := catch_scope.

Lemma closure_data {W} f xs (v : W) w :
  outer_route f xs v = PythonFrame tt ->
  f = 49 ∧ xs = [] ∧ ∃ d, object_at (rebound_heap w) f d ∧
    extra_edges d = closure_fixed f ++ closure_inputs tt f xs.
Proof.
  unfold outer_route. case_bool_decide as Hsel; last by case_bool_decide.
  destruct Hsel as [-> ->]. intros _. do 2 (split; first done). by eexists.
Qed.

Lemma closure_roots {W} f xs (v : W) w :
  outer_route f xs v = PythonFrame tt ->
  Forall (live (rebound_heap w)) (closure_fixed f ++ closure_inputs tt f xs).
Proof.
  intros Hsel. destruct (closure_data f xs v w Hsel) as [_ [_ (d & Hd & Hedges)]].
  exact (capture_roots_live _ _ _ _ _ (rebound_closed w) Hd Hedges).
Qed.

Definition closure_code suppress (_ : unit) (_ : nat) (_ : list nat) := rebound_job suppress.
Definition rebound_thunk suppress :=
  job_participant (statement_frame_jobs (closure_code suppress) closure_inputs) statement_reply.
Definition outer_program suppress :=
  mixed outer_route (rebound_thunk suppress) (callbacks (reject_call 13)).
Definition outer_calls suppress := stack_semantics (outer_program suppress).

Section Execution.
  Variable suppress : bool.

  Lemma closure_outcome w : effect_at (call (outer_calls suppress) 49 []) w (rebound_answer suppress) w.
  Proof.
    intros r after.
    rewrite (task_call outer_route (statement_frame_jobs (closure_code suppress) closure_inputs)
      statement_reply (callbacks (reject_call 13)) tt 49 [] w r after eq_refl).
    split.
    - intros (answer & Hfinish & <-).
      apply (rebound_job_runs suppress w) in Hfinish as (t & Haction & [= ->]).
      by apply (rebound_exact suppress w) in Haction as [-> ->].
    - intros [-> ->]. exists (rebound_result suppress). split; last done.
      apply (rebound_job_runs suppress w). exists w. split; last done. by apply rebound_exact.
  Qed.

  Theorem outer_result w : effect_at (call (outer_calls suppress) 50 [49]) w (rebound_answer suppress) w.
  Proof.
    intros out u. rewrite (call_selected (outer_calls suppress) 50 [49] w (NativeEntry Relay) eq_refl)
      native_relay_run. apply closure_outcome.
  Qed.

  Theorem outer_returns w r after :
    stack_terminates (outer_program suppress) (Dispatching 50 [49] []) (w,None) r after <->
    r = rebound_answer suppress ∧ after = w.
  Proof. rewrite call_termination. exact (outer_result w r after). Qed.
End Execution.
