From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Items ReturnObject ListEdits ListPop
  RelativeIndex FrameLink FrameExecution ReturnTrace RetryPop MeasuredUpdate PopTrace PopRules UpdateTrace Replay.

Section Retry.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable x y : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation active := (relative_model limit fault fail).
  Local Notation changed := (edit_state w x header (without_item items i)).
  Hypothesis Hrow : published_row header ListPayload items x w.
  Hypothesis Hhit : at_index items i = Some y.

  Local Lemma selected_read out after :
    read_payload active n x w out after <-> out = Returned y ∧ after = w.
  Proof.
    cbn [read_payload relative_model].
    rewrite (relative_exact (item_action fault) n header ListPayload items x w Hrow).
    rewrite (item_exact _ _ _ _ _ _ _ _ _ Hrow). by rewrite /item_result Hhit.
  Qed.

  Local Notation failed := (λ e, fail = true ∧ e = fault).
  Local Notation read := (read_payload active n x).
  Local Notation change := (λ _ : Id, invoke_callback active n x).

  Local Lemma attempt_exact k out after :
    update_trace read change w k out after <-> attempt_exit w y changed failed k out after.
  Proof.
    rewrite (relative_trace_exact limit fault fail x w header items n Hrow).
    rewrite /attempt_exit /pop_outcome /item_result /pop_cost /pop_after Hhit.
    destruct out; naive_solver.
  Qed.

  Definition retry_exit (k : nat) (out : api_result Id Id) after :=
    (k = 4 ∧ out = Returned y ∧ after = changed) ∨
    (fail = true ∧ ((k = 7 ∧ out = Returned y ∧ after = changed) ∨
      (k = 5 ∧ out = Raised fault ∧ after = w))).

  Theorem retry_object_exact k out after :
    object_steps active (Running [x] (retry_pop n)) w None k out after <->
    retry_exit k out after.
  Proof.
    rewrite replay_steps; last first.
    { intros e mid Hread. by apply selected_read in Hread as [Hbad _]. }
    have Hsummary : replay_exit w y changed failed k out after <-> retry_exit k out after.
    { rewrite /retry_exit /replay_exit. naive_solver. }
    rewrite -Hsummary. split.
    - eapply replay_outcomes. intros j r last. by apply attempt_exact.
    - eapply replay_realize. intros j r last. by apply attempt_exact.
  Qed.

  Definition retry_measurement k out after :=
    linked_run active (Callee (Running [x] (retry_pop n)) (ReturnLength 0))
      (inl ((w,None),None)) k out (after,pending_error out).

  Local Notation seen := (length_result (inspect_length limit fault changed y)).
  Definition retry_measured_exit k out after :=
    ((k = 6 ∨ (fail = true ∧ k = 9)) ∧ out = seen ∧ after = changed) ∨
    (fail = true ∧ k = 6 ∧ out = Raised fault ∧ after = w).

  (* A failed second deletion and a first-attempt success followed by
     a raising method can take the same number of steps. The postcondition
     records the world and the branch as well as the counter. *)
  Theorem retry_measurement_exact k out after :
    retry_measurement k out after <-> retry_measured_exit k out after.
  Proof.
    rewrite /retry_measurement delivery_trace. split.
    - intros (count & r & mid & Hrun & Hnext).
      apply retry_object_exact in Hrun as
        [(-> & -> & ->)|(Hfail & [(-> & -> & ->)|(-> & -> & ->)])].
      + left. destruct Hnext as [-> Hnext]. split; first by left. by apply measure_current in Hnext.
      + left. destruct Hnext as [-> Hnext]. split; first by right. by apply measure_current in Hnext.
      + destruct Hnext as [-> [-> ->]]. by right.
    - intros [([->|[Hfail ->]] & -> & ->)|(Hfail & -> & -> & ->)].
      + exists 4, (Returned y), changed. split; first by apply retry_object_exact; left.
        split; first done. by apply measure_current.
      + exists 7, (Returned y), changed. split.
        * apply retry_object_exact. right. split; first done. by left.
        * split; first done. by apply measure_current.
      + exists 5, (Raised fault), w. split; last done.
        apply retry_object_exact. right. split; first done. by right.
  Qed.

  (* With a restored row and a non-mutating capture, adding one retry
     changes the possible costs but preserves all outcomes and stores.
     This equality concerns the nondeterministic deletion model. *)
  Theorem retry_same_results out after :
    (∃ k, retry_measurement k out after) <->
    (∃ k, measurement_run active n n x w k out after).
  Proof.
    have Hone := measured_pop_exact limit fault fail x w header items n Hrow.
    split.
    - intros (k & Hrun). apply retry_measurement_exact in Hrun as
        [(_ & -> & ->)|(Hfail & _ & -> & ->)].
      + exists 6. apply Hone. rewrite /measured_exit Hhit. by left.
      + exists 3. apply Hone. rewrite /measured_exit Hhit. by right.
    - intros (k & Hrun). apply Hone in Hrun. rewrite /measured_exit Hhit in Hrun.
      destruct Hrun as [(_ & -> & ->)|(Hfail & _ & -> & ->)].
      + exists 6. apply retry_measurement_exact. left. split; first by left. done.
      + exists 6. apply retry_measurement_exact. by right.
  Qed.
End Retry.
