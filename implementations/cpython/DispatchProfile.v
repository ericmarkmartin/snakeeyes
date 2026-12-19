From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects CallStack CallExecution.
From SnakeEyes.Palladium Require Import StackWP StackRuns StackObservation
  CallbackFrames NestedCalls NestedFrames.
From SnakeEyes.CAPI Require Import NativeReserve NativeSegment.
From SnakeEyes.Examples.CFunctions Require Import MixedPrograms.
From SnakeEyes.CPython Require Import EchoPath NestedAgreement NestedInstance NestedRuns
  FramedAgreement NestedStack DispatchBinding DispatchInstance DispatchRealization DispatchSafety DispatchChain NestedCountSafety.

Local Open Scope nat_scope.

(* A new choice of installed helper bodies and physical storage
   discharges local obligations once. The transfer theorem and the
   finite chain construction are independent of that choice. *)
Record dispatch_profile (initial : state) := {
  profile_link : ∀ direct,
    dispatch_installation handles symbols_here dispatch_sites (slot_choice direct)
      initial 1 nested_tail;
  profile_reject : chain_fallback;
  profile_failure : rejection_rule handles dispatch_sites initial 1 nested_tail profile_reject;
  (* The two outcomes may have different stack sizes at the same address. *)
  profile_leaf : bool -> state;
  profile_error_steps : rejection_path initial (profile_leaf true).(st_heap) profile_reject;
  profile_steps : advances (to_rtexpr echo_expr) initial (of_val (val_of_loc (handle 11)))
    (profile_leaf false);
  profile_reserve : ∀ fails (k : nat), (8192 + 16 * k ≤ max_alloc_end)%Z ->
    reserve initial (profile_leaf fails).(st_heap) initial k
}.

Definition fits_profile initial depth fails :=
  (8192 + 16 * (helper_space dispatch_sites initial + call_space 6 depth fails)%nat
    ≤ max_alloc_end)%Z.

Definition profile_program initial (installed : dispatch_profile initial) depth fails direct :=
  dispatch_with depth fails handles symbols_here dispatch_sites (slot_choice direct)
    (profile_reject _ installed).

Section Profile.
  Variable initial : state.
  Variable installed : dispatch_profile initial.
  Variable depth : nat.
  Variable fails : bool.
  Variable direct : routes.
  Variable log : list nat.
  Local Notation target := (profile_program initial installed depth fails direct).
  Local Notation top := (Dispatching 13 [10;thunk_id depth] []).
  Local Notation start := (((tt,log),initial),None).
  Local Notation low := (stack_terminates target top start).
  Local Notation observe := (observation depth fails handles 1 nested_tail log).

  Lemma profile_observed :
    adequate (Λ:=stack_language target) NotStuck top start
      (λ r s, checked_exit handles dispatch_sites initial r s.1.2 ∧ observe r s).
  Proof.
    unfold profile_program, observation. destruct fails.
    - apply dispatch_error_observed; first exact (profile_link _ installed direct).
      + split; first done. by left.
      + exact (profile_failure _ installed).
    - apply dispatch_success_observed; first exact (profile_link _ installed direct).
      split; first done. by left.
  Qed.

  Lemma profile_safe :
    adequate (Λ:=stack_language target) NotStuck top start observe.
  Proof. eapply adequate_project. exact profile_observed. Qed.

  Theorem profile_projection r u :
    low r u -> source_run depth fails r ∧ u.1 = (tt,log) ∧ observe r (u,pending r).
  Proof.
    intros Hrun.
    have Hobs := stack_observe _ _ _ _ _ _ profile_safe Hrun.
    destruct (observable _ _ _ _ _ _ _ _ Hobs) as (Hr & _ & Hlog). by split_and!.
  Qed.

  Theorem profile_agreement :
    fits_profile initial depth fails ->
    ∀ r, source_run depth fails r <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r. split.
    - intros Hr. apply source_exact in Hr as ->.
      destruct (reaches_dispatch depth fails handles symbols_here dispatch_sites
        (slot_choice direct) (profile_reject _ installed) initial 1 nested_tail
        (profile_link _ installed direct) (profile_failure _ installed) log
        (profile_leaf _ installed) (profile_error_steps _ installed) (λ _, profile_steps _ installed)
        (profile_reserve _ installed fails _ Hroom)) as (τ & Hrun & _).
      by exists τ.
    - intros [τ Hrun]. exact (proj1 (profile_projection _ _ Hrun)).
  Qed.

  Variable use_python : PythonCallbacks.policy unit nat.
  Local Notation source := (framed_program depth fails use_python).

  Theorem profile_replacement P :
    adequate (Λ:=stack_language source) NotStuck top (tt,None) P ->
    adequate (Λ:=stack_language target) NotStuck top start
      (λ r s, P r (tt,s.2) ∧ observe r s).
  Proof. intros H. exact (transfer_framed _ _ _ _ _ _ _ H profile_safe). Qed.

  Theorem profile_exits :
    fits_profile initial depth fails ->
    ∀ r, stack_terminates source top (tt,None) r tt <-> ∃ τ, low r ((tt,log),τ).
  Proof.
    intros Hroom r. rewrite -(profile_agreement Hroom r) source_exact. apply framed_returns.
  Qed.
End Profile.
