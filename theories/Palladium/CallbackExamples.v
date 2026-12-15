From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named NamedRuns
  Analysis Identity PairAnalysis PairBootstrap PairExamples CaughtExamples TimingExamples
  CallbackRefinement CallbackScript ImplementedCalls.

Local Open Scope string_scope.
Local Notation start :=
  (pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7)).
Local Notation locals := [("a",3);("b",7)].
Local Notation primitive := (sequence_model 100%Z 5).
Local Notation installed policy := (installed_model 100%Z 5 "x" receivers policy).
Local Notation calls := (callback_calls CheckAfter TryAppendSelf).
Local Notation trace := (script_trace primitive "x" calls 3 start).

Example emitted_body :
  script_body "x" calls =
    NCall TryAppendSelf "x" (NCall MayFail "x" (NReturnConstant 0)).
Proof. done. Qed.

Example callee_safe :
  adequate (Λ := named_machine primitive) NotStuck
    (script_start "x" calls 3) (start,None)
    (λ out σ, ∃ r, out = script_exit r ∧ σ.2 = pending_error r ∧
      finishing 5 (hook_action 5 TryAppendSelf) 3 start r σ.1).
Proof.
  apply callback_body_safe. exists (Returned tt), once, receiver_header, [7;4].
  split; [done|by left].
Qed.

(* Early exit skips the second primitive. Later failures and normal
   returns both preserve the first primitive's append. *)
Example callee_fails_early : trace (Raised 5) start 1.
Proof.
  eapply named_prepend; last exact (language.nsteps_refl _).
  eapply NCallStep with (v := 3) (r := Raised 5); first done.
  exists receiver_header, [7;4]. split; [done|by right].
Qed.

Example callee_fails_late : trace (Raised 5) once 2.
Proof.
  eapply named_prepend.
  { eapply NCallStep with (v := 3) (r := Returned tt) (after := once); first done.
    exists receiver_header, [7;4]. split; [done|by left]. }
  eapply named_prepend; last exact (language.nsteps_refl _).
  eapply NCallStep with (v := 3) (r := Raised 5); first done.
  split; [by right|done].
Qed.

Example callee_succeeds : trace (Returned tt) once 3.
Proof.
  eapply named_prepend.
  { eapply NCallStep with (v := 3) (r := Returned tt) (after := once); first done.
    exists receiver_header, [7;4]. split; [done|by left]. }
  eapply named_prepend.
  { eapply NCallStep with (v := 3) (r := Returned tt) (after := once); first done.
    split; [by left|done]. }
  eapply named_prepend; first apply NConstantStep. exact (language.nsteps_refl _).
Qed.

(* A single typing derivation for the caller supports the full
   callback or a shorter implementation without late failure. *)
Theorem retry_under_both_implementations policy :
  adequate (Λ := named_machine (installed policy)) NotStuck
    (NamedFrame locals [] retry_callback) (start,None)
    (λ out σ, (∃ z, out = Returned z ∧ (3 <= z <= 4)%Z) ∧ exit_valid objects out σ).
Proof.
  eapply (pair_report_bound TrackUpdates 100%Z 5 (two_lists true 7) receivers (pair_headers true)
    pair_kinds (pair_rows 7) "a" "b"); [done| |done|done| | | |].
  - by apply check_closed_exact.
  - by apply check_live_exact.
  - apply dispatch_sound.
  - exact (eq_refl (Some (Report (Some (Interval 3 4)) false))).
  - intros [z|e]; [intros H; by exists z|by intros [H _]].
Qed.

Example direct_cannot_fail_late :
  ¬ invoke_callback (installed DirectReturn) (MayRaiseAfter TryAppendSelf)
    3 start (Raised 5) once.
Proof.
  intros Hact. apply callback_body_exact in Hact.
  destruct Hact as (header & items & Hrow & [[Hbad _]|[_ Heq]]); first discriminate.
  have Hdiff : payloads (storage once) !! 3 ≠ payloads (storage start) !! 3 by done.
  by rewrite Heq in Hdiff.
Qed.
