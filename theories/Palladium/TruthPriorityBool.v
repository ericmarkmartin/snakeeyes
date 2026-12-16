From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples MethodExamples MethodEffect
  MethodAppend Safety Length Analysis Decision DecisionTrace DecisionObserve DecisionMethod
  TruthSafety TruthType TruthPredict TruthExamples TruthAppend TruthPriority TruthPriorityRun.

(* The same ordinary length implementation is installed, but this
   subtype's boolean method wins. A false test still changes the row. *)
Section Boolean.
  Variable limit : Z.
  Local Notation active := (guarded_model limit).
  Local Notation ask := (append_question limit).
  Local Notation start := (enter [3] [] guarded_length).

  Definition boolean_guard_run k out after :=
    decision_run active ask start (before_method,None) k out (after,pending_error out).

  Theorem boolean_guard_exact k out after :
    boolean_guard_run k out after <->
      (k = 2 ∧ out = Returned 0%Z ∧ after = after_method) ∨
      (k = 1 ∧ out = Raised 5 ∧ after = before_method).
  Proof.
    rewrite /boolean_guard_run guarded_length_run. split.
    - intros (r & mid & Ha & Hexit). apply append_question_exact in Ha.
      destruct Ha as [[-> ->]|[-> ->]].
      + by left; destruct Hexit as (-> & -> & ->).
      + by right; destruct Hexit as (-> & -> & ->).
    - intros [[-> [-> ->]]|[-> [-> ->]]].
      + exists (Returned false), after_method. split; last done.
        apply append_question_exact. by left.
      + exists (Raised 5), before_method. split; last done.
        apply append_question_exact. by right.
  Qed.

  (* Neither a known count nor evidence for sq_length is needed. *)
  Theorem boolean_guard_safe :
    adequate (Λ := decision_machine active ask) NotStuck start (before_method,None)
      (λ out σ, exit_valid objects out σ ∧
        ((out = Returned 0%Z ∧ σ = (after_method,None)) ∨
         (out = Raised 5 ∧ σ = (before_method,Some 5)))).
  Proof.
    have Hstart : before_method = truth_start ListPayload (Override 7).
    { change (SequenceState (storage (initial_state ListPayload))
        (<[2 := Override 7]> (<[2 := StoredLength]>(∅ : gmap nat length_slot))) =
          truth_start ListPayload (Override 7)).
      by rewrite insert_insert_eq. }
    eapply decision_observation.
    - rewrite Hstart. apply (alias_decision_safe active ask 5 (starting_heap ListPayload)
        3 receiver_header ListPayload receiver_items {[2 := Override 7]} 0
        (Facts None None) [] guarded_length (Report (Some (singleton_range 0)) true)
        (λ _, True)); [|done| |done| |done].
      + apply check_closed_exact. vm_compute. reflexivity.
      + by apply check_live_exact.
      + intros γ η δ. apply (method_tree_typed TrackUpdates limit 5 guarded_methods ask
          (predict_truth TrackUpdates limit ListPayload (Some append_test))
          γ η δ 3 receiver_header ListPayload 0 receiver_items (Facts None None) []);
          [|done|by constructor|done].
        apply (truth_inspector _ _ _ (bool_class (Some append_test))).
    - intros k out [after pending] Hrun [_ Hvalid]. split; first done.
      have Hp : pending = pending_error out by exact (proj1 Hvalid). subst pending.
      apply (boolean_guard_exact k out after) in Hrun.
      by destruct Hrun as [(_ & -> & ->)|(_ & -> & ->)]; [left|right].
  Qed.
End Boolean.
