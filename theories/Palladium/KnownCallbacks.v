From Stdlib Require Import String ZArith.
From iris.program_logic Require Import language adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects CheckGraph Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Binding Sequences Safety Examples Named
  Analysis Identity PairAnalysis ResolvedPair PairBootstrap PairExamples CaughtExamples
  TimingExamples CallbackRefinement CallbackScript ImplementedCalls CallbackExamples HookLabels.

Local Open Scope string_scope.
Local Notation model := (paired_model 100%Z 5 receivers).
Local Notation profile := (profile_of (pair_headers true) pair_kinds).
Local Notation start :=
  (pair_start (two_lists true 7) receivers (pair_headers true) pair_kinds (pair_rows 7)).
Local Notation locals := [("a",3);("b",7)].
Local Notation analyze select :=
  (analyze_resolved select TrackUpdates 100%Z profile "a" "b" (starting_pair (pair_rows 7))).
Local Notation dispatch policy := (dispatch_callbacks 100%Z 5 "x" receivers policy).

Section Client.
  Context {G : Type}.
  Variable select : G -> paired_call.
  Variable impl : G -> runtime_action (sequence_state nat) nat unit.
  Local Notation machine := (named_machine (Name := string) (callback_layer model impl)).

  Lemma exact_client body z :
    realizes_labels model select impl ->
    analyze select body = Some (single_value z) ->
    adequate (Λ := machine) NotStuck (NamedFrame locals [] body) (start,None)
      (λ out σ, out = Returned z ∧ exit_valid objects out σ).
  Proof.
    intros Hlabels Hreport.
    eapply (pair_report_resolved TrackUpdates 100%Z 5 (two_lists true 7) receivers (pair_headers true)
      pair_kinds (pair_rows 7) "a" "b"); [done| |done|done| |exact Hlabels|exact Hreport|].
    - by apply check_closed_exact.
    - by apply check_live_exact.
    - intros out Hout. eapply proves_value_sound; last exact Hout.
      by rewrite /proves_value /single_value /= Z.eqb_refl.
  Qed.
End Client.

(* Resolving the implementation changes neither the operational
   callback table nor the client's code. *)
Example effective_summary :
  analyze id retry_callback = Some (Report (Some (Interval 3 4)) false) ∧
  analyze (dispatch_labels DirectReturn) retry_callback = Some (single_value 3%Z) ∧
  analyze (dispatch_labels CheckAfter) retry_callback = Some (Report (Some (Interval 3 4)) false).
Proof. done. Qed.

Theorem direct_retry_exact :
  adequate (Λ := named_machine (installed_model 100%Z 5 "x" receivers DirectReturn))
    NotStuck (NamedFrame locals [] retry_callback) (start,None)
    (λ out σ, out = Returned 3%Z ∧ exit_valid objects out σ).
Proof.
  apply (exact_client (dispatch_labels DirectReturn) (dispatch DirectReturn));
    [apply resolve_dispatch|done].
Qed.

Example late_callback_rejects_direct_summary :
  ¬ realizes_labels model (dispatch_labels DirectReturn) (dispatch CheckAfter).
Proof.
  intros Hwrong.
  have Hready : enabled (hook_action 5 TryAppendSelf) 3 start.
  { exists (Returned tt), once, receiver_header, [7;4]. split; [done|by left]. }
  have Hlate : dispatch CheckAfter (MayRaiseAfter TryAppendSelf) 3 start (Raised 5) once.
  { split; first by apply callback_ready. exists 2. exact callee_fails_late. }
  destruct (Hwrong (MayRaiseAfter TryAppendSelf) 3 start Hready) as [_ Hstep].
  apply direct_cannot_fail_late. apply callback_body_exact. by apply Hstep.
Qed.

(* The actual labels can also be opaque names. Neither primitive hook
   labels nor the verification vocabulary occur in this client. *)
Inductive external_name := TryGrow | Grow.
Definition growth_table f :=
  match f with
  | TryGrow => (DirectReturn,TryAppendSelf)
  | Grow => (DirectReturn,AppendSelf)
  end.

Definition external_retry : named string external_name :=
  NTryCall TryGrow "a" (NReturnLength "a") "error"
    (NCall Grow "a" (NReturnLength "a")).

Theorem external_retry_exact :
  adequate (Λ := named_machine (callback_layer model (table_body 100%Z 5 "x" growth_table)))
    NotStuck (NamedFrame locals [] external_retry) (start,None)
    (λ out σ, out = Returned 3%Z ∧ exit_valid objects out σ).
Proof.
  apply (exact_client (table_label growth_table)); [apply resolve_table|done].
Qed.
