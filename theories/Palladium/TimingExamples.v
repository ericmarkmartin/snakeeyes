From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named Analysis
  Identity PairAnalysis PairBootstrap PairExamples CaughtExamples NamedRuns.

Local Open Scope string_scope.

Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation machine := (named_machine (Name := string) model).
Local Notation start :=
  (pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7)).
Local Notation locals := [("a",3);("b",7)].
Local Notation recovered := (("error",5)::locals).
Local Notation steps := (language.nsteps (Λ := machine)).
Local Notation profile := (profile_of (pair_headers true) pair_kinds).

Definition retry_callback : named string paired_call :=
  NTryCall (MayRaiseAfter TryAppendSelf) "a" (NReturnLength "a") "error" retry_body.

(* A retry in the handler can now double the append. *)
Example inferred_retry_range :
  test_pair TrackUpdates true retry_append = Some (single_value 3%Z) ∧
  test_pair TrackUpdates true retry_callback = Some (Report (Some (Interval 3 4)) false) ∧
  check_pair TrackUpdates 100%Z profile "a" "b" (starting_pair (pair_rows 7))
    retry_callback 3%Z = false.
Proof. done. Qed.

Theorem retry_callback_safe :
  adequate (Λ := machine) NotStuck (NamedFrame locals [] retry_callback) (start,None)
    (λ out σ, (∃ z, out = Returned z ∧ (3 <= z <= 4)%Z) ∧ exit_valid objects out σ).
Proof.
  eapply (pair_report_sound TrackUpdates 100%Z 5 (two_lists true 7) receivers (pair_headers true)
    pair_kinds (pair_rows 7) "a" "b"); [done| |done|done| | |].
  - by apply check_closed_exact.
  - by apply check_live_exact.
  - exact (eq_refl (Some (Report (Some (Interval 3 4)) false))).
  - intros [z|e]; [intros H; by exists z|by intros [H _]].
Qed.

Definition once := append_self start 3 receiver_header [7;4].
Definition twice := append_self once 3 receiver_header [7;4;3].

(* The following traces realize both bounds. In both, the first
   callback raises error 5, and the handler makes the same call. *)
Example retry_early_failure :
  steps 4 ([NamedFrame locals [] retry_callback],(start,None)) []
    ([NamedFinished (Returned 3%Z)],(once,None)).
Proof.
  eapply named_prepend with (q := NamedCatching locals [] 5 "error" retry_body)
    (τ := (start,Some 5)).
  { eapply NTryCallStep with (v := 3) (r := Raised 5); first done.
    exists (Raised 5). split; last by left. exists receiver_header, [7;4]. split; [done|by right]. }
  eapply named_prepend; first apply NCaptureStep.
  eapply named_prepend with (q := NamedFrame recovered [] (NReturnLength "a")) (τ := (once,None)).
  { eapply NCallStep with (v := 3) (r := Returned tt); first done.
    by exists receiver_header, [7;4]. }
  eapply named_prepend; last exact (language.nsteps_refl (Λ := machine) _).
  eapply NLengthStep with (v := 3) (r := inspect_length 100%Z 5 once 3); first done.
  by apply size_exact.
Qed.

Example retry_late_failure :
  steps 4 ([NamedFrame locals [] retry_callback],(start,None)) []
    ([NamedFinished (Returned 4%Z)],(twice,None)).
Proof.
  eapply named_prepend with (q := NamedCatching locals [] 5 "error" retry_body)
    (τ := (once,Some 5)).
  { eapply NTryCallStep with (v := 3) (r := Raised 5); first done.
    exists (Returned tt). split; last by right. exists receiver_header, [7;4]. split; [done|by left]. }
  eapply named_prepend; first apply NCaptureStep.
  eapply named_prepend with (q := NamedFrame recovered [] (NReturnLength "a")) (τ := (twice,None)).
  { eapply NCallStep with (v := 3) (r := Returned tt); first done.
    by exists receiver_header, [7;4;3]. }
  eapply named_prepend; last exact (language.nsteps_refl (Λ := machine) _).
  eapply NLengthStep with (v := 3) (r := inspect_length 100%Z 5 twice 3); first done.
  by apply size_exact.
Qed.

Theorem no_single_retry_value z : ¬ pair_safe true 7 retry_callback z.
Proof.
  intros Hsafe.
  have Hthree : Returned 3%Z = (Returned z : outcome nat).
  { refine (proj1 (adequate_result _ _ _ _ Hsafe [] (once,None) (Returned 3%Z) _)).
    apply erased_steps_nsteps. exists 4, []. exact retry_early_failure. }
  have Hfour : Returned 4%Z = (Returned z : outcome nat).
  { refine (proj1 (adequate_result _ _ _ _ Hsafe [] (twice,None) (Returned 4%Z) _)).
    apply erased_steps_nsteps. exists 4, []. exact retry_late_failure. }
  congruence.
Qed.

Definition slot_then_error : named string paired_call :=
  NTryCall (MayRaiseAfter (Install (Override 7))) "b"
    (NReturnLength "a") "error" (NReturnLength "a").

Example same_slot_after_user_failure : pair_safe true 4 slot_then_error 7%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example distinct_slot_after_user_failure : pair_safe false 4 slot_then_error 2%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

Example uncaught_error_after_mutation :
  test_pair TrackUpdates true
    (NCall (MayRaiseAfter AppendSelf) "a" (NReturnLength "a")) =
    Some (Report (Some (singleton_range 3)) true).
Proof. done. Qed.
