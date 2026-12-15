From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Items ReturnObject ListEdits ListPop
  RelativeIndex FrameLink FrameExecution ReturnTrace RetryPop MeasuredUpdate PopTrace.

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

  Local Lemma selected_erase out after :
    invoke_callback active n x w out after <->
    (out = Returned tt ∧ after = changed) ∨ (fail = true ∧ out = Raised fault ∧ after = w).
  Proof.
    cbn [invoke_callback relative_model].
    rewrite (relative_exact (λ j, erase_action fault fail (cut_one j))
      n header ListPayload items x w Hrow).
    by apply erase_exact.
  Qed.

  (* The same read and deletion run in both frames. On the second
     visit, the caught exception and first read shift the receiver's
     index. They do not change its identity or the chosen occurrence. *)
  Local Notation entry j handler :=
    (BindItem j n (guarded_call n (S j) (ReturnObject 0) handler)).
  Local Notation attempt xs j handler :=
    (object_steps active (Running xs (entry j handler)) w None).
  Local Notation rejected xs handler :=
    (object_steps active (resume_call (y::xs) (ReturnObject 0) handler (Raised fault))
      w (Some fault)).
  Local Notation ok out after := (out = Returned y ∧ after = changed).

  Local Lemma attempt_exact xs j handler k out after :
    xs !! j = Some x ->
    attempt xs j handler k out after <->
    (k = 4 ∧ ok out after) ∨ (fail = true ∧ ∃ count, k = S (S count) ∧
      rejected xs handler count out after).
  Proof.
    intros Hj. rewrite (read_steps active xs j x _ _ _ _ _ _ Hj).
    have Hnext : (y::xs) !! S j = Some x by done.
    have Hsuccess : resume_call (y::xs) (ReturnObject 0) handler (Returned tt) =
        Running (y::xs) (ReturnObject 0) by destruct handler.
    split.
    - intros (a & value & mid & -> & Hread & Hstep).
      apply selected_read in Hread as [-> ->].
      apply (invoke_steps active _ _ _ _ _ _ _ _ _ _ Hnext) in Hstep as
        (b & result & last & -> & Hcall & Htail).
      apply selected_erase in Hcall as [[-> ->]|[Hfail [-> ->]]].
      + left. rewrite Hsuccess in Htail. apply (publish_steps active _ _ y) in Htail; [by destruct Htail as (-> & -> & ->)|done].
      + right. split; first done. by exists b.
    - intros [(-> & -> & ->)|(Hfail & b & -> & Htail)].
      + exists 3, (Returned y), w. split; first done. split; first by apply selected_read.
        apply (invoke_steps active _ _ _ _ _ _ _ _ _ _ Hnext).
        exists 2, (Returned tt), changed. split; first done.
        split; first by apply selected_erase; left. rewrite Hsuccess. by apply (publish_steps active _ _ y).
      + exists (S b), (Returned y), w. split; first done. split; first by apply selected_read.
        apply (invoke_steps active _ _ _ _ _ _ _ _ _ _ Hnext).
        exists b, (Raised fault), w. split; first done.
        split; first by apply selected_erase; right. done.
  Qed.

  Definition retry_exit k out after :=
    (k = 4 ∧ ok out after) ∨
    (fail = true ∧ ((k = 7 ∧ ok out after) ∨ (k = 5 ∧ out = Raised fault ∧ after = w))).

  Theorem retry_object_exact k out after :
    object_steps active (Running [x] (retry_pop n)) w None k out after <->
    retry_exit k out after.
  Proof.
    change (attempt [x] 0 (Some (entry 2 None)) k out after <-> retry_exit k out after).
    rewrite (attempt_exact [x] 0 _ _ _ _ eq_refl).
    split.
    - intros [Hsuccess|(Hfail & count & -> & Herr)]; first by left.
      right. split; first done.
      apply capture_steps in Herr as (rest & -> & Hnext).
      apply (attempt_exact [fault;y;x] 2 None _ _ _ eq_refl) in Hnext as
        [(-> & -> & ->)|(_ & k & -> & Htail)]; first by left.
      apply stopped_error in Htail as (-> & -> & ->). by right.
    - intros [Hsuccess|(Hfail & Hfinal)]; first by left.
      right. split; first done. destruct Hfinal as [(-> & -> & ->)|(-> & -> & ->)].
      + exists 5. split; first done. apply capture_steps. exists 4. split; first done.
        apply (attempt_exact [fault;y;x] 2 None _ _ _ eq_refl). by left.
      + exists 3. split; first done. apply capture_steps. exists 2. split; first done.
        apply (attempt_exact [fault;y;x] 2 None _ _ _ eq_refl). right. split; first done.
        exists 0. split; first done. by apply stopped_error.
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
