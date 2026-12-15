From Stdlib Require Import String ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences Safety Examples Named Analysis
  Identity PairAnalysis PairBootstrap PairExamples ListEdits.

Local Open Scope string_scope.

Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation start :=
  (pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7)).
Local Notation locals := [("a",3);("b",7)].

Definition retry_append : named string paired_call :=
  NTryCall (ApplyHook TryAppendSelf) "a" (NReturnLength "a") "error"
    (NCall (ApplyHook AppendSelf) "a" (NReturnLength "a")).

(* Both branches are enabled from exactly the same configuration.
   Failure leaves a pending error for the capture transition. *)
Example first_attempt_succeeds :
  named_step model (NamedFrame locals [] retry_append) (start,None)
    (NamedFrame locals [] (NReturnLength "a"))
    (append_self start 3 receiver_header [7;4],None).
Proof.
  eapply NTryCallStep with (v := 3) (r := Returned tt); first done.
  exists receiver_header, [7;4]. split; [done|by left].
Qed.

Definition retry_body : named string paired_call :=
  NCall (ApplyHook AppendSelf) "a" (NReturnLength "a").

Example first_attempt_fails :
  named_step model (NamedFrame locals [] retry_append) (start,None)
    (NamedCatching locals [] 5 "error" retry_body) (start,Some 5).
Proof.
  eapply NTryCallStep with (v := 3) (r := Raised 5); first done.
  exists receiver_header, [7;4]. split; [done|by right].
Qed.

Example retry_with_clear_indicator :
  named_step model (NamedCatching locals [] 5 "error" retry_body) (start,Some 5)
    (NamedFrame (("error",5)::locals) [] retry_body) (start,None).
Proof. apply NCaptureStep. Qed.

Example exactly_one_append : pair_safe true 7 retry_append 3%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; right|done]. Qed.

(* A failed append preserved the earlier write to a[0]. The handler
   can still load that cell to mutate b twice. *)
Definition recover_through_alias : named string paired_call :=
  NCall (EditList (ReplaceFrom 0 Second)) "a"
    (NTryCall (ApplyHook TryAppendSelf) "a" (NReturnLength "a") "failed"
      (NBindItem "alias" "a" 0
        (NCall (ApplyHook AppendSelf) "alias"
          (NCall (ApplyHook AppendSelf) "b" (NReturnLength "b"))))).

Example failure_preserves_pre_call_memory : pair_safe false 4 recover_through_alias 3%Z.
Proof. apply (from_pair_check TrackUpdates); [by right; left|done]. Qed.

(* A raw replacement has no out-of-range success path. Retrying with
   index zero establishes the identity of the reloaded value. *)
Definition recover_replace : named string paired_call :=
  NTryCall (EditList (ReplaceFrom 2 First)) "a" (NReturnConstant 99) "caught"
    (NTryCall (EditList (ReplaceFrom 0 Second)) "a"
      (NBindItem "recovered" "a" 0 (NReturnLength "recovered"))
      "second" (NReturnConstant 98)).

Example only_reachable_paths_count : pair_safe true 3 recover_replace 1%Z.
Proof. apply (from_pair_check TrackUpdates); [by left|done]. Qed.

Definition two_possible_counts : named string paired_call :=
  NTryCall (ApplyHook TryAppendSelf) "a" (NReturnLength "a")
    "error" (NReturnLength "a").

Example catching_removes_the_exception :
  test_pair TrackUpdates false two_possible_counts =
    Some (Report (Some (Interval 2 3)) false).
Proof. done. Qed.

(* The operand's payload is unknown, but MayFail requires only a live
   object. The handler does not need a guard to make this call. *)
Definition independent_failure : named string paired_call :=
  NBindItem "unknown" "a" 0
    (NTryCall (ApplyHook MayFail) "unknown" (NReturnLength "a")
      "ignored" (NReturnLength "a")).

Example live_argument_is_enough : pair_safe true 4 independent_failure 2%Z.
Proof. apply (from_pair_check ForgetWrites); [by right; left|done]. Qed.

Definition cleanup_and_raise : named string paired_call :=
  NTryCall (ApplyHook AbortCall) "a" (NReturnConstant 99) "error"
    (NCopy "saved" "error"
      (NTryCall (ApplyHook MayFail) "b" (NRaiseLocal "saved")
        "cleanup_failure" (NRaiseLocal "saved"))).

Example cannot_raise_an_arbitrary_local :
  test_pair TrackUpdates true (NRaiseLocal "b") = None ∧
  test_pair TrackUpdates true cleanup_and_raise = Some only_error.
Proof. done. Qed.

Example reraise_after_cleanup :
  adequate (Λ := named_machine model) NotStuck
    (NamedFrame locals [] cleanup_and_raise) (start,None)
    (λ out σ, out = Raised 5 ∧ exit_valid objects out σ).
Proof.
  eapply (pair_report_sound TrackUpdates 100%Z 5 (two_lists true 7) receivers (pair_headers true)
    pair_kinds (pair_rows 7) "a" "b"); [done| |done|done| | |].
  - by apply check_closed_exact.
  - by apply check_live_exact.
  - exact (eq_refl (Some only_error)).
  - intros [z|e]; first done. by intros [_ ->].
Qed.
