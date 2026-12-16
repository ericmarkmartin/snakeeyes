From Stdlib Require Import ZArith Lia.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result CheckGraph.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Examples MethodExamples MethodEffect
  MethodAppend Safety Length Analysis Decision DecisionTrace DecisionObserve DecisionMethod
  SeparateTruth TruthSafety TruthPriority TruthPriorityRun.

(* Test and measure the same receiver using different effective
   methods. An empty payload skips even a method that could raise. *)
Definition guarded_summary limit test count k :=
  check_method_tree TrackUpdates limit ListPayload guarded_methods
    (separate_prediction limit test) 0 [] guarded_length (Facts count k).

Example skip_unknown_method :
  guarded_summary 100 (Some StoredLength) (Some 0) None = Some (single_value 0).
Proof. done. Qed.

Example reject_unknown_method :
  guarded_summary 100 (Some StoredLength) (Some 2) None = None.
Proof. done. Qed.

Example absent_truth_uses_true :
  guarded_summary 100 None (Some 0) (Some RaisingLength) = Some only_error.
Proof. done. Qed.

Example overridden_truth_skips_size :
  guarded_summary 100 (Some (Override 0)) (Some 2) (Some RaisingLength) =
    Some (single_value 0).
Proof. done. Qed.

Section Safety.
  Variable limit : Z.
  Local Notation active := (guarded_model limit).
  Local Notation ask := (inherited_truth limit).
  Local Notation safe := (adequate (Λ := decision_machine active ask) NotStuck
    (enter [3] [] guarded_length)).

  Lemma check_full_guard (Hlimit : (7 <= limit)%Z) :
    guarded_summary limit (Some StoredLength) (Some 2) (Some (Override 7)) =
      Some (Report (Some (singleton_range 7)) true).
  Proof.
    have H2 : Z.leb 2 limit = true by apply Z.leb_le; lia.
    have H7 : Z.leb 7 limit = true by apply Z.leb_le.
    cbv -[Z.leb]. by rewrite H2 H7.
  Qed.

  Lemma check_empty_guard (Hlimit : (0 <= limit)%Z) :
    guarded_summary limit (Some StoredLength) (Some 0) None = Some (single_value 0).
  Proof.
    have H0 : Z.leb 0 limit = true by apply Z.leb_le.
    cbv -[Z.leb]. by rewrite H0.
  Qed.
  (* Combine the inferred result with the exact post-call graph.
     The receiver may have any ordinary method on the skipped path. *)
  Lemma checked_guard h xs methods known r :
    let w := alias_start h 3 receiver_header ListPayload xs methods in
    heap_closed h -> live h 5 ->
    object_at h 3 (sequence_record receiver_header (Published ListPayload xs)) ->
    slot_evidence w 2 known -> (Z.of_nat (length xs) <= limit)%Z ->
    guarded_summary limit (Some StoredLength) (Some (length xs)) known = Some r ->
    safe (w,None) (λ out σ, admits 5 r out ∧ exit_valid objects out σ ∧
      guarded_run limit w out σ.1).
  Proof.
    intros w Hclosed Hlive Hobj Hslot Hlimit Hcheck. eapply decision_observation.
    - apply (separate_method_safe TrackUpdates limit 5 guarded_methods {[2 := StoredLength]}
        h 3 receiver_header ListPayload xs methods 0 (Facts (Some (length xs)) known)
        [] [] guarded_length r (admits 5 r));
        [done|done|done|done|done|by constructor|exact Hcheck|done].
    - intros k out [after pending] Hrun [Hr Hvalid]. split; first done.
      split; first done.
      have Hp : pending = pending_error out by exact (proj1 Hvalid). subst pending.
      have Hslot' : effective_slot (truth_world {[2 := StoredLength]} w) 3 = Some StoredLength.
      { rewrite /effective_slot. change (objects (truth_world {[2 := StoredLength]} w) !! 3 =
          Some (Some (sequence_record receiver_header (Published ListPayload xs)))) in Hobj.
        by rewrite Hobj. }
      have Hrow : payloads (storage w) !! 3 = Some (receiver_header,Published ListPayload xs)
        by done.
      have Htest := inherited_count limit 5 {[2 := StoredLength]} 3 w receiver_header
        ListPayload xs Hslot' Hrow Hlimit.
      have Hsteps : k = 2.
      { apply (guarded_known active ask 3 w _ w _ _ _ Htest) in Hrun.
        by destruct (negb _); destruct Hrun. }
      by subst k.
  Qed.

  Theorem empty_guard_safe (Hlimit : (0 <= limit)%Z) :
    safe (empty_before,None) (λ out σ, out = Returned 0%Z ∧
      σ = (empty_before,None) ∧ exit_valid objects out σ).
  Proof.
    eapply decision_observation.
    - apply (checked_guard (objects (clear_payload before_method 3 receiver_header)) []
        {[2 := Override 7]} None (single_value 0)); [| |done|done|exact Hlimit|by apply check_empty_guard].
      + apply check_closed_exact. vm_compute. reflexivity.
      + by apply check_live_exact.
    - intros k out [after pending] Hrun (_ & Hvalid & Htrace).
      apply (skip_size limit Hlimit) in Htrace as [-> Hafter]. simpl in Hafter. subst after.
      have Hp : pending = None by exact (proj1 Hvalid). subst pending. done.
  Qed.

  Theorem full_guard_safe (Hlimit : (7 <= limit)%Z) :
    safe (before_method,None) (λ out σ, exit_valid objects out σ ∧
      ((out = Returned 7%Z ∧ σ = (after_method,None)) ∨
       (out = Raised 5 ∧ σ = (before_method,Some 5)))).
  Proof.
    have Hstart : before_method =
        alias_start (starting_heap ListPayload) 3 receiver_header ListPayload
          receiver_items {[2 := Override 7]}.
    { change (SequenceState (storage (initial_state ListPayload))
        (<[2 := Override 7]> (<[2 := StoredLength]>(∅ : gmap nat length_slot))) =
        alias_start (starting_heap ListPayload) 3 receiver_header ListPayload
          receiver_items {[2 := Override 7]}).
      by rewrite insert_insert_eq. }
    eapply decision_observation.
    - rewrite Hstart. apply (checked_guard (starting_heap ListPayload) receiver_items
        {[2 := Override 7]} (Some (Override 7)) (Report (Some (singleton_range 7)) true)); [| |done|done|simpl;lia|by apply check_full_guard].
      + apply check_closed_exact. vm_compute. reflexivity.
      + by apply check_live_exact.
    - intros k out [after pending] Hrun (_ & Hvalid & Htrace).
      split; first done. have -> : pending = pending_error out by exact (proj1 Hvalid).
      rewrite -Hstart in Htrace. apply (guarded_outcomes limit Hlimit) in Htrace.
      by simpl in Htrace; destruct Htrace as [[-> ->]|[-> ->]]; [left|right].
  Qed.
End Safety.
