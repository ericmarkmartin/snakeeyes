From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage CheckGraph Truth Effects.
From SnakeEyes.Palladium Require Import Language Safety Sequences Length Examples MethodExamples
  Analysis Decision DecisionTrace DecisionObserve TruthTest TruthSequence TruthPredict TruthSafety
  TruthExamples TruthRun.

(* A status-returning boolean method. Success appends a self edge and
   returns false. Allocation failure leaves the original list intact.
   The nonzero length method is shadowed on both paths. *)
Definition append_test := BooleanMethod TryAppendSelf (Some false).
Definition append_question limit := question limit 5 (bool_class (Some append_test)).
Definition append_outcome r after :=
  (r = Returned false ∧ after = after_method) ∨ (r = Raised 5 ∧ after = before_method).

Section Append.
  Variable limit : Z.
  Variable op : truth_operation.
  Local Notation m := (sequence_model limit 5).
  Local Notation ask := (append_question limit).
  Local Notation start := (enter [3] [] (truth_program op 0)).
  Local Notation steps := (decision_run m ask start (before_method,None)).

  Lemma append_question_exact r after :
    ask tt 3 before_method r after <-> append_outcome r after.
  Proof.
    rewrite /append_question (boolean_selected limit 5 (bool_class (Some append_test))
      3 before_method append_test _ _ eq_refl).
    split.
    - intros (u & (hd & items & Hrow & Hstep) & ->).
      have Hstart : payloads (storage before_method) !! 3 =
          Some (receiver_header,Published ListPayload receiver_items) by done.
      rewrite Hstart in Hrow. injection Hrow as <- <-.
      destruct Hstep as [[-> ->]|[-> ->]]; [by left|by right].
    - intros [[-> ->]|[-> ->]].
      + exists (Returned tt). split; last done. exists receiver_header, receiver_items.
        split; first done. by left.
      + exists (Raised 5). split; last done. exists receiver_header, receiver_items.
        split; first done. by right.
  Qed.

  Definition append_test_run r after :=
    steps (truth_steps r) (truth_value op r) (after,pending r).

  Corollary append_test_exact r after :
    append_test_run r after <-> append_outcome r after.
  Proof.
    rewrite /append_test_run (truth_run_exact m ask op [3] [] 0 3 before_method eq_refl).
    apply append_question_exact.
  Qed.

  Theorem append_test_safe :
    adequate (Λ := decision_machine m ask) NotStuck start (before_method,None)
      (λ out σ, exit_valid objects out σ ∧ ∃ r after, append_outcome r after ∧
        out = truth_value op r ∧ σ = (after,pending r)).
  Proof.
    eapply decision_observation.
    - have Hstart : before_method = truth_start ListPayload (Override 7).
      { change (SequenceState (storage (initial_state ListPayload))
          (<[2 := Override 7]> (<[2 := StoredLength]>(∅ : gmap nat length_slot))) = truth_start ListPayload (Override 7)).
        by rewrite insert_insert_eq. }
      rewrite Hstart. apply (truth_safe TrackUpdates limit 5 (bool_class (Some append_test))
        (starting_heap ListPayload) 3 receiver_header ListPayload receiver_items
        {[2 := Override 7]} 0 (Facts (Some 2) (Some (Override 7))) [] []
        (truth_program op 0) (Report (Some (singleton_range (truth_int op false))) true)
        (λ _, True)); [|done| |done|done|by constructor|by destruct op|done].
      + apply check_closed_exact. vm_compute. reflexivity.
      + by apply check_live_exact.
    - intros k out σ Hrun [_ Hvalid]. split; first done.
      apply (truth_executions m ask op [3] [] 0 3 before_method eq_refl)
        in Hrun as (r & after & Ha & -> & -> & ->).
      exists r, after. split; last done. by apply append_question_exact.
  Qed.
End Append.
