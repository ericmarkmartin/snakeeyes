From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage Truth.
From SnakeEyes.Palladium Require Import Language Safety Sequences Examples FixedFrame Decision
  DecisionScope DecisionTrace DecisionObserve TruthSequence TruthExamples.

Section Method.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable table : gmap Id boolean_method.
  Variable x : Id.
  Variable w : sequence_state Id.
  Variable hd : sequence_header Id.
  Variable items : list Id.
  Local Notation answer b := (finish_boolean fault b (Returned tt)).
  Local Notation changed := (append_self w x hd items).

  (* Failure of the boolean conversion commits the hook's effects.
     A callback that fails before writing would be a different method. *)
  Lemma append_boolean b out after :
    bool_lookup table w x = Some (BooleanMethod AppendSelf b) ->
    payloads (storage w) !! x = Some (hd,Published ListPayload items) ->
    (question limit fault table tt x w out after <-> out = answer b ∧ after = changed).
  Proof.
    intros Hmethod Hrow. rewrite (boolean_selected _ _ _ _ _ _ _ _ Hmethod).
    split.
    - intros (r & (header & ys & Hp & -> & ->) & ->).
      rewrite Hrow in Hp. by injection Hp as <- <-.
    - intros [-> ->]. exists (Returned tt). split; last done. by exists hd, items.
  Qed.

  Corollary append_raises {Slot F} (m : runtime_model (sequence_state Id) Id Slot F)
      xs zs i yes no :
    xs !! i = Some x ->
    bool_lookup table w x = Some (BooleanMethod AppendSelf None) ->
    payloads (storage w) !! x = Some (hd,Published ListPayload items) ->
    fixed_decision m (question limit fault table) (Deciding xs zs tt i yes no)
      (w,None) 1 (Raised fault) (changed,Some fault).
  Proof.
    intros Hi Hmethod Hrow.
    eapply (fixed_test _ _ _ _ _ _ _ _ _ _ (Raised fault) changed); first exact Hi.
    - intros out after. exact (append_boolean None out after Hmethod Hrow).
    - apply fixed_body. apply fixed_final.
  Qed.
End Method.

Definition append_failure := question 100%Z 5
  (bool_class (Some (BooleanMethod AppendSelf None))).
Definition failure_start := truth_start ListPayload StoredLength.
Definition failure_final := append_self failure_start 3 receiver_header receiver_items.

Example failure_trace :
  fixed_decision example_model append_failure (enter [3;3] [] probe_after_test)
    (failure_start,None) 1 (Raised 5) (failure_final,Some 5).
Proof. by eapply (append_raises _ _ _ 3 _ receiver_header receiver_items). Qed.

Example committed_test_failure :
  adequate (Λ := decision_machine example_model append_failure) NotStuck
    (enter [3;3] [] probe_after_test) (failure_start,None)
    (λ out σ, out = Raised 5 ∧ σ.2 = Some 5 ∧ exit_valid objects out σ ∧
      payloads (storage σ.1) !! 3 = Some (receiver_header,Published ListPayload [4;4;3])).
Proof.
  eapply decision_observation; first exact append_then_raise.
  intros k out σ Hrun [_ Hvalid]. apply failure_trace in Hrun as (-> & -> & ->). done.
Qed.
