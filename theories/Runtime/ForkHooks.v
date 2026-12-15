From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
Import ListNotations.

Inductive fork_phase := BeforeFork | AfterParent | AfterChild.
Inductive fork_branch := FailedFork | ParentFork (child_pid : positive) | ChildFork.

Definition in_child branch := match branch with ChildFork => true | _ => false end.
Definition fork_number branch : Z :=
  match branch with FailedFork => -1 | ParentFork pid => Z.pos pid | ChildFork => 0 end.
Definition after_phase branch := if in_child branch then AfterChild else AfterParent.

Lemma child_zero branch : fork_number branch = 0%Z <-> branch = ChildFork.
Proof. destruct branch; simpl; split; congruence. Qed.

Lemma branch_unique branch other :
  fork_number branch = fork_number other -> branch = other.
Proof. destruct branch, other; simpl; congruence. Qed.

(* The ordering of the callbacks is part of the public protocol.
   A callback may register another hook or raise an exception. *)
Definition hook_order {F : Type} phase (hooks : list F) :=
  match phase with BeforeFork => rev hooks | _ => hooks end.

Record hook_model (W F O E : Type) := HookModel {
  registrations : fork_phase -> W -> option (list F);
  copy_hooks : fork_phase -> list F -> effect W unit E;
  invoke_hook : F -> effect W O E;
  release_result : O -> W -> W -> Prop;
  report_hook : option F -> E -> W -> W -> Prop;
  release_copy : list F -> W -> W -> Prop
}.
Arguments HookModel {W F O E} _ _ _ _ _ _.
Arguments registrations {W F O E} _.
Arguments copy_hooks {W F O E} _.
Arguments invoke_hook {W F O E} _.
Arguments release_result {W F O E} _.
Arguments report_hook {W F O E} _.
Arguments release_copy {W F O E} _.

Section Hooks.
  Context {W F O E : Type}.
  Variable hooks : hook_model W F O E.
  Implicit Types (w after : W) (fs : list F) (f : F).

  Definition run_hook f w after :=
    exists out mid, invoke_hook hooks f w out mid /\
      match out with
      | Returned obj => release_result hooks obj mid after
      | Raised e => report_hook hooks (Some f) e mid after
      end.

  Fixpoint run_list fs w after : Prop :=
    match fs with
    | [] => after = w
    | f :: rest => exists mid, run_hook f w mid /\ run_list rest mid after
    end.

  Definition run_hooks phase w after :=
    match registrations hooks phase w with
    | None => after = w
    | Some fs =>
        (exists e mid, copy_hooks hooks phase fs w (Raised e) mid /\
          report_hook hooks None e mid after) \/
        (exists start done, copy_hooks hooks phase fs w (Returned tt) start /\
          run_list (hook_order phase fs) start done /\
          release_copy hooks (hook_order phase fs) done after)
    end.

  Lemma unraisable_continues f fs w failed resumed e after :
    invoke_hook hooks f w (Raised e) failed -> report_hook hooks (Some f) e failed resumed ->
    run_list fs resumed after -> run_list (f :: fs) w after.
  Proof.
    intros Hcall Hreport Hrest. exists resumed. split; last done.
    by exists (Raised e), failed.
  Qed.

  Lemma copied_order phase fs w after :
    registrations hooks phase w = Some fs ->
    (forall e mid, ~ copy_hooks hooks phase fs w (Raised e) mid) ->
    run_hooks phase w after ->
    exists start done, copy_hooks hooks phase fs w (Returned tt) start /\
      run_list (hook_order phase fs) start done /\ release_copy hooks (hook_order phase fs) done after.
  Proof.
    intros Hreg Hcopied. rewrite /run_hooks Hreg. intros [(e & mid & Hbad & _)|Hok]; last done.
    by exfalso; eapply Hcopied.
  Qed.

  Lemma snapshot_before f g w mid after :
    run_hook g w mid -> run_hook f mid after -> run_list (hook_order BeforeFork [f;g]) w after.
  Proof. intros Hg Hf. exists mid. split; first done. by exists after. Qed.

  Lemma snapshot_after branch f g w mid after :
    run_hook f w mid -> run_hook g mid after ->
    run_list (hook_order (after_phase branch) [f;g]) w after.
  Proof.
    intros Hf Hg. destruct branch; exists mid; split; try done; by exists after.
  Qed.
End Hooks.

(* These milestones describe successful return on the pinned Linux
   backend. A stage can include reentrant cleanup and arbitrary world
   changes. Fail-stop paths need no returning transition. *)
Inductive fork_stage :=
| LockImports | SuspendWorkers | LockRegistry
| UnlockRegistry | ResumeWorkers | UnlockImports
| RebuildRuntime | RefreshIdentity | RebuildExecution | RemoveOtherStates
| DisposeOtherStates | RebuildImports | ResetSignals | DisposeOtherInterpreters
| RepairInstrumentation.

Definition prepare_stages := [LockImports; SuspendWorkers; LockRegistry].
Definition parent_stages := [UnlockRegistry; ResumeWorkers; UnlockImports].
Definition child_prefix := [RebuildRuntime; RefreshIdentity; RebuildExecution; RemoveOtherStates].
Definition child_suffix :=
  [DisposeOtherStates; RebuildImports; UnlockImports; ResetSignals;
   DisposeOtherInterpreters; RepairInstrumentation].
Definition child_stages := child_prefix ++ ResumeWorkers :: child_suffix.
Definition recovery_stages branch := if in_child branch then child_stages else parent_stages.

Record fork_model (W F O E : Type) := ForkModel {
  fork_hooks : hook_model W F O E;
  main_ready : W -> Prop;
  stage : fork_stage -> W -> W -> Prop;
  clone_process : W -> fork_branch -> W -> Prop
}.
Arguments ForkModel {W F O E} _ _ _ _.
Arguments fork_hooks {W F O E} _.
Arguments main_ready {W F O E} _.
Arguments stage {W F O E} _.
Arguments clone_process {W F O E} _.

Section Process.
  Context {W F O E : Type}.
  Variable model : fork_model W F O E.
  Implicit Types (w frozen copied after : W) (branch : fork_branch).

  Fixpoint stages (work : list fork_stage) w after : Prop :=
    match work with
    | [] => after = w
    | event :: rest => exists mid, stage model event w mid /\ stages rest mid after
    end.

  Definition prepare w frozen :=
    main_ready model w /\ exists mid, run_hooks (fork_hooks model) BeforeFork w mid /\
      stages prepare_stages mid frozen.

  Definition recover branch copied after :=
    exists resumed, stages (recovery_stages branch) copied resumed /\
      run_hooks (fork_hooks model) (after_phase branch) resumed after /\ main_ready model after.

  Definition fork_step w branch after :=
    exists frozen copied, prepare w frozen /\ clone_process model frozen branch copied /\
      recover branch copied after.

  Lemma failure_uses_parent w after :
    fork_step w FailedFork after ->
    exists frozen copied resumed, prepare w frozen /\ clone_process model frozen FailedFork copied /\
      stages parent_stages copied resumed /\
      run_hooks (fork_hooks model) AfterParent resumed after /\ main_ready model after.
  Proof.
    intros (frozen & copied & Hprepare & Hclone & resumed & Hsteps & Hafter).
    by exists frozen, copied, resumed.
  Qed.

  Lemma split_stages first rest w after :
    stages (first ++ rest) w after -> exists mid, stages first w mid /\ stages rest mid after.
  Proof.
    revert w. induction first as [|ev first IH]; intros w Hsteps.
    - by exists w.
    - destruct Hsteps as (next & Hev & Hrest). destruct (IH next Hrest) as (mid & Hfirst & Htail).
      exists mid. split; last done. by exists next.
  Qed.

  Lemma resume_before_dispose copied after :
    recover ChildFork copied after ->
    exists removed resumed ready, stages child_prefix copied removed /\
      stage model ResumeWorkers removed resumed /\ stages child_suffix resumed ready /\
      run_hooks (fork_hooks model) AfterChild ready after /\ main_ready model after.
  Proof.
    intros (ready & Hsteps & Hafter).
    destruct (split_stages child_prefix (ResumeWorkers :: child_suffix) copied ready Hsteps)
      as (removed & Hprefix & resumed & Hresume & Hrest).
    by exists removed, resumed, ready.
  Qed.
End Process.
