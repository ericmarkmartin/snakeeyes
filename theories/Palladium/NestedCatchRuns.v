From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Lowering Expression ExpressionMachine Phases PhaseRuns
  ManagerControl ManagerJobs StatementSlots WithTail WithTailRuns StatementRaise StatementRecovery
  StatementFinally StatementAssign Statements StatementCheck StatementRuns CatchDecision CatchJobs CatchSlot NestedCatch.

Section Source.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Local Notation result := (local_effect W Id Id Id).
  Local Notation expr s names e := (statement_expression (api s) table names (Expr.Return e)).

  (* The caught frame is pushed exactly once. Each test runs in
     that frame, with the state left by the previous test. *)
  Fixpoint suite_effect s names (source : Suite.source Name) : result :=
    match source with
    | Suite.Leaf stmt => evaluate_statement_with api model table missing s names stmt
    | Suite.Try body cases =>
        attempt (suite_effect s names body)
          (λ e, handler_effect (push_frame (Some e) s) names e cases)
    | Suite.With op name body next => λ xs,
        scoped_statement (model s) (suite_effect s (name::names) body)
          (suite_effect s (name::names) next) (resolve name names) (expr s names op xs) xs
    | Suite.Finally mode body cleanup =>
        guaranteed mode (suite_effect s names body)
          (λ prior, suite_effect (exit_stack s prior) names cleanup)
    | Suite.Evaluate rhs dest next =>
        assign_effect (LocalStore.locate dest names) (expr s names rhs)
          (suite_effect s (LocalStore.after_names dest names) next)
    end
  with handler_effect t names e (cases : Suite.handlers Name) : result :=
    match cases with
    | Suite.Guard guard target body rest =>
        select_catch (policy t) e (expr t names guard)
          (λ b : bool, if b then arm_effect (arm_slot target) e
             (suite_effect t (arm_names target names) body)
           else handler_effect t names e rest)
    | Suite.Always body => suite_effect t names body
    | Suite.Escape => bare_raise missing t
    end.

  Lemma nested_layout :
    (∀ body s names, keeps_layout (suite_effect s names body)) ∧
    (∀ cases t names e, keeps_layout (handler_effect t names e cases)).
  Proof.
    apply Suite.induction.
    - intros. apply statement_layout_with.
    - intros body Hb cases Hc s names. apply attempt_layout; [apply Hb|intros; apply Hc].
    - intros op name body Hb next Hn s names xs w out u Hrun.
      exact (scope_keeps_layout (model s) _ _ _ _ xs w out u
        (Hb s (name::names)) (Hn s (name::names)) Hrun).
    - intros mode body Hb cleanup Hc s names.
      apply guaranteed_layout; [apply Hb|intros; apply Hc].
    - intros rhs dest next Hn s names. apply assign_layout, Hn.
    - intros guard target body Hb rest Hr t names e xs w out u ([[]|error] & mid & _ & Hstep).
      + exact (arm_layout _ _ _ (Hb t (arm_names target names)) _ _ _ _ Hstep).
      + by apply (Hr t names e _ _ _ _ Hstep).
      + by destruct Hstep as [-> _].
    - intros body Hb t names e. apply Hb.
    - by intros t names e xs w out u (error & _ & ->).
  Qed.

  Lemma suite_layout s names body : keeps_layout (suite_effect s names body).
  Proof. apply (proj1 nested_layout). Qed.
End Source.

Section Machine.
  Context {W Id : Type}.
  Local Notation state := (W * option Id)%type.
  Variable jobs : handler_stack Id -> manager_jobs state Id Id Id.
  Variable run : handler_stack Id -> expression_job state Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Local Notation job := (list Id -> sequential_job state (local_result Id Id Id))%type.

  Fixpoint suite_job s (code : Suite.code) : job :=
    match code with
    | Suite.Leaf stmt => statement_job_with jobs run missing s stmt
    | Suite.Try body cases =>
        attempt_job (suite_job s body) (λ e, handler_job (push_frame (Some e) s) e cases)
    | Suite.With ops old body next => λ xs,
        scope_job (jobs s) (suite_job s body) (suite_job s next) old (run s xs ops) xs
    | Suite.Finally mode body cleanup =>
        finally_job mode (suite_job s body) (λ prior, suite_job (exit_stack s prior) cleanup)
    | Suite.Evaluate ops place next =>
        assign_job place (λ xs,run s xs ops) (suite_job s next)
    end
  with handler_job t e (cases : Suite.arms) : job :=
    match cases with
    | Suite.Guard ops slot body rest =>
        select_job (policy t) e (λ xs, run t xs ops)
          (λ b : bool, if b then arm_job slot e (suite_job t body) else handler_job t e rest)
    | Suite.Always body => suite_job t body
    | Suite.Escape => raise_job missing t
    end.
End Machine.

Section Runs.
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
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Local Notation effect := (suite_effect api model table missing policy).
  Local Notation arms := (handler_effect api model table missing policy).
  Local Notation execute := (suite_job jobs run missing policy).
  Local Notation choose := (handler_job jobs run missing policy).
  Local Notation layout := (suite_layout api model table missing policy).

  Theorem nested_exact :
    (∀ (source : Suite.source Name) s names code xs w,
      length xs = length names -> check_suite table names source = Some code ->
      job_effect (execute s code xs) w None (effect s names source xs w) local_pending) ∧
    (∀ (cases : Suite.handlers Name) t names code xs e w,
      length xs = length names -> check_handlers table names cases = Some code ->
      job_effect (choose t e code xs) w None (arms t names e cases xs w) local_pending).
  Proof.
    apply Suite.induction.
    - intros stmt s names code xs w Hlen Hcheck.
      apply fmap_Some in Hcheck as (ops & Hops & ->).
      by apply (statement_exact_with api model table jobs run unused Hjobs Hrun missing).
    - intros body Hb cases Hc s names code xs w Hlen Hcheck.
      apply checked_try in Hcheck as (first & rest & -> & Hfirst & Hrest).
      apply attempt_exact; first by apply Hb.
      intros ys e u Hfail. apply Hc; last done.
      have He : length ys = length xs := layout s names body _ _ _ _ Hfail. by rewrite He.
    - intros op name body Hb next Hn s names code xs w Hlen Hcheck.
      apply checked_with in Hcheck as (header & inner & follow & -> & Hh & Hi & Hf).
      apply (scoped_exact (model s) (unused s) _ _ _ (jobs s) _ _ (Hjobs s)).
      + intros v u. apply Hb; last done. by simpl; rewrite Hlen.
      + intros ys u Hys. apply Hn; last done. by rewrite Hys Hlen.
      + apply suite_layout.
      + by apply Hrun.
    - intros mode body Hb cleanup Hc s names code xs w Hlen Hcheck.
      apply checked_finally in Hcheck as (first & tail & -> & Hfirst & Htail).
      apply finally_exact; first by apply Hb.
      intros ys prior u Hwork. apply Hc; last done.
      have He : length ys = length xs := layout s names body _ _ _ _ Hwork. by rewrite He.
    - intros rhs dest next Hn s names code xs w Hlen Hcheck.
      apply checked_eval in Hcheck as (ops & tail & -> & Hrhs & Htail).
      apply assign_exact; first by apply Hrun.
      intros v u. apply Hn; last done. by apply LocalStore.length_after.
    - intros guard target body Hb rest Hr t names code xs e w Hlen Hcheck.
      apply checked_guard in Hcheck as (ops & inside & tail & -> & _ & Hg & Hi & Htail).
      apply select_exact; first by apply Hrun.
      intros [|] u; last by apply Hr.
      apply arm_exact. apply Hb; last done. by apply arm_length.
    - intros body Hb t names code xs e w Hlen Hcheck.
      apply fmap_Some in Hcheck as (inside & Hi & ->). by apply Hb.
    - intros t names code xs e w _ [= <-]. apply raise_exact.
  Qed.

  Theorem suite_exact s names (source : Suite.source Name) code xs w :
    lower_suite table names (length xs) source = Some code ->
    job_effect (execute s code xs) w None (effect s names source xs w) local_pending.
  Proof.
    intros Hlower. apply lower_suite_valid in Hlower as (_ & Hlen & Hcheck). by apply (proj1 nested_exact).
  Qed.
End Runs.
