From Stdlib Require Import ZArith.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Effects.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Identity Items ReturnObject FrameLink
  FrameExecution FixedFrame TupleReaders TupleSafety.

Section Trace.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault x wanted : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable i j : Z.
  Variable w : sequence_state Id.
  Hypothesis Hrow : payloads (storage w) !! x = Some (header,Published TuplePayload items).
  Local Notation active := (paired_model limit fault (x,wanted)).
  Local Notation matches := (at_index items i = Some wanted).
  Local Notation first := (validation fault x wanted items i).
  Local Notation answer := (readers_answer fault wanted items i j).

  Definition validate_cost :=
    match at_index items i with None => 1 | Some _ => 4 end.
  Definition test_cost :=
    match at_index items j with
    | None => 1
    | Some z => if decide (z = wanted) then 3 else 4
    end.
  Definition readers_cost := validate_cost + S (if decide matches then test_cost else 0).

  Local Lemma guard_exact y v mid :
    guard_action fault (x,wanted) Second y w v mid <->
    v = (if decide (y = wanted) then Returned tt else Raised fault) ∧ mid = w.
  Proof.
    rewrite /guard_action /pick /=. destruct (decide (y = wanted)); intuition congruence.
  Qed.

  Lemma validate_trace :
    fixed_frame (return_model active) (Running [x] (validate_item i)) ((w,None),None)
      validate_cost (result_status first) ((w,result_channel first),pending_error first).
  Proof.
    have Hread := fixed_before_return (item_action fault i) x w (item_result fault items i) w
      (λ a b, item_exact _ _ _ _ _ _ _ a b Hrow).
    rewrite /validate_cost /validation.
    destruct (at_index items i) as [y|] eqn:Hi; rewrite /item_result Hi in Hread.
    - eapply fixed_read; [done|exact Hread|].
      have Hcall := fixed_before_return (guard_action fault (x,wanted) Second) y w _ w
        (guard_exact y).
      eapply fixed_try; [done|exact Hcall|].
      destruct (decide (y = wanted)) as [->|Hne].
      + rewrite decide_True; last done. apply fixed_publish. done.
      + rewrite decide_False; last congruence. apply fixed_capture.
        eapply fixed_raise; done.
    - eapply fixed_read; [done|exact Hread|apply fixed_final].
  Qed.

  Lemma test_trace :
    fixed_frame active (Running [x] (test_item j)) (w,None) test_cost
      (test_answer fault wanted items j) (w,pending_error (test_answer fault wanted items j)).
  Proof.
    have Hread := λ a b, item_exact fault j x w _ _ _ a b Hrow.
    rewrite /test_cost /test_answer.
    destruct (at_index items j) as [y|] eqn:Hj; rewrite /item_result Hj in Hread.
    - destruct (decide (y = wanted)) as [Heq|Hne].
      + have Hcall := guard_exact y. rewrite decide_True // in Hcall.
        eapply fixed_read; [done|exact Hread|].
        eapply fixed_try; [done|exact Hcall|apply fixed_constant].
      + have Hcall := guard_exact y. rewrite decide_False // in Hcall.
        eapply fixed_read; [done|exact Hread|].
        eapply fixed_try; [done|exact Hcall|]. apply fixed_capture. apply fixed_constant.
    - eapply fixed_read; [done|exact Hread|apply fixed_final].
  Qed.

  (* Failure in validation bypasses the caller. The state equality
     records all unrelated rows and all effective slots as well. *)
  Theorem tuple_trace k result final :
    linked_run active (tuple_pair x i j) (inl ((w,None),None)) k result final <->
      k = readers_cost ∧ result = answer ∧ final = (w,pending_error answer).
  Proof.
    eapply (fixed_link active _ _ _ first w _ _ _ _ validate_trace).
    rewrite /validation /readers_answer. destruct (decide matches).
    - exact test_trace.
    - apply fixed_final.
  Qed.
End Trace.
