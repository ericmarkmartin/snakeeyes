From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects EffectTrace ExceptionStack
  Interop NativeExamples CallStack Participants CallExecution NativeStack NativeStackRuns.
From SnakeEyes.Palladium Require Import StackProgram StackRuns Phases PhaseRuns StatementSlots
  WithTailRuns JobFrame JobFrameRuns StatementFrame HandledProgram ReadDuringSafety
  ReaderManager ReaderManagerRuns CheckedVerdict CheckedManager.

Local Open Scope nat_scope.

(* The zero-argument closure captures its code and three initial
   locals. The active exception belongs to the invoking scope.
   Registration evidence belongs to the binding. *)
Definition reading_route {W} (registered : W -> bool)
    (f : nat) (xs : list nat) (w : W) : destination unit callback :=
  if bool_decide (f = 68 ∧ xs = [] ∧ registered w = true) then PythonFrame tt else
  if bool_decide (f = 69 ∧ length xs = 1) then NativeEntry Relay else OtherEntry.

Lemma reading_unary {W} (registered : W -> bool) f xs w k :
  reading_route registered f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  unfold reading_route. repeat case_bool_decide; try discriminate. intros _.
  destruct xs as [|x [|y ys]]; simpl in *; eauto; naive_solver.
Qed.

Lemma reading_selected {W} (registered : W -> bool) f xs w :
  reading_route registered f xs w = PythonFrame tt <->
    f = 68 ∧ xs = [] ∧ registered w = true.
Proof. unfold reading_route. repeat case_bool_decide; naive_solver. Qed.

Definition reading_locals (_ : unit) (_ : nat) (_ : list nat) := probe_inputs 56 13.
Definition reading_fixed (_ : nat) := [66].
Definition reading_scope (_ : nat) (_ : list nat) := observed_outer.
Definition reading_answer verdict := probe_answer verdict observed_outer 56.

Lemma reading_captures :
  ∃ d, object_at probe_heap 68 d ∧ extra_edges d = reading_fixed 68 ++ reading_locals tt 68 [].
Proof. by eexists. Qed.

Inductive reading_case :=
  | UseService (verdict : probe_truth)
  | RunMethod (mode : check_body).

Definition reading_prediction choice :=
  match choice with
  | UseService verdict => verdict
  | RunMethod mode => projected_verdict mode
  end.

Section Closure.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Variable choice : reading_case.
  Local Notation verdict := (reading_prediction choice).
  Definition reading_closure (_ : unit) (_ : nat) :=
    match choice with
    | UseService v => probe_job impl v observed_outer
    | RunMethod mode => tested_job impl mode observed_outer
    end.
  Definition reading_action (_ : nat) :=
    match choice with
    | UseService v => probe_action impl v observed_outer
    | RunMethod mode => tested_action impl mode observed_outer
    end.
  Definition reading_jobs := statement_frame_jobs reading_closure reading_locals.
  Definition reading_python := job_participant reading_jobs statement_reply.

  Lemma reading_finishes w :
    exact_reads impl w -> ∀ out τ,
    job_finishes (reading_jobs tt 68 []) (w,None) out τ <->
      out = probe_result verdict observed_outer 56 ∧ τ = (w,local_pending out).
  Proof.
    intros Hread. unfold reading_jobs, statement_frame_jobs, reading_closure.
    destruct choice as [v|mode].
    - exact (probe_complete impl w Hread v observed_outer 56 13).
    - exact (tested_complete impl mode w Hread observed_outer false 13).
  Qed.

  Context {C K : Type}.
  Variable native : participant W nat nat (option callback) C K.
  Variable registered : W -> bool.
  Local Notation route := (reading_route registered).
  Local Notation m := (stack_semantics (mixed route reading_python native)).

  Lemma reading_closure_at w :
    registered w = true -> exact_reads impl w ->
    effect_at (call m 68 []) w (reading_answer verdict) w.
  Proof.
    intros Hreg Hread r u.
    rewrite (task_call route reading_jobs statement_reply native tt 68 [] w r u
      (proj2 (reading_selected _ _ _ _) ltac:(by repeat split))).
    split.
    - intros (answer & Hrun & <-).
      by apply (reading_finishes w Hread) in Hrun as [-> [= ->]].
    - intros [-> ->]. exists (probe_result verdict observed_outer 56). split; last done.
      by apply (reading_finishes w Hread).
  Qed.
End Closure.

Definition public_reading choice :=
  mixed (reading_route (λ _,true)) (reading_python logical_reader choice) (callbacks (reject_call 13)).
Definition reader_public verdict := public_reading (UseService verdict).

Theorem public_reading_effect choice w r u :
  stack_terminates (public_reading choice) (Dispatching 69 [68] []) (w,None) r u <->
    r = reading_answer (reading_prediction choice) ∧ u = w.
Proof.
  rewrite call_termination (call_selected (stack_semantics (public_reading choice))
    69 [68] w (NativeEntry Relay) eq_refl) native_relay_run.
  exact (reading_closure_at logical_reader choice _ (λ _,true) w eq_refl
    (logical_reader_exact w) r u).
Qed.

Theorem reader_public_returns verdict w r u :
  stack_terminates (reader_public verdict) (Dispatching 69 [68] []) (w,None) r u <->
    r = reading_answer verdict ∧ u = w.
Proof. apply public_reading_effect. Qed.

Theorem public_method_agrees mode w r u :
  stack_terminates (public_reading (RunMethod mode)) (Dispatching 69 [68] []) (w,None) r u <->
  stack_terminates (reader_public (projected_verdict mode)) (Dispatching 69 [68] []) (w,None) r u.
Proof. by rewrite public_reading_effect reader_public_returns. Qed.
