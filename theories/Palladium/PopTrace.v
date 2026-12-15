From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences Items ListEdits ListPop PopRules
  RelativeIndex RelativePop UpdateTrace MeasuredUpdate.

Section Steps.
  Context `{Countable Id}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable x : Id.
  Variable w : sequence_state Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation active := (relative_model limit fault fallible).
  Local Notation change := (λ _ : Id, invoke_callback active n x).
  Local Notation trace := (update_trace (read_payload active n x) change w).
  Local Notation changed := (edit_state w x header (without_item items i)).
  Hypothesis Hrow : published_row header ListPayload items x w.

  Lemma relative_trace_exact count out after :
    trace count out after <->
    pop_outcome fault fallible items i out ∧ count = pop_cost items i out ∧
    after = pop_after x w header items i out.
  Proof.
    split; last first.
    { intros [Hout [-> ->]]. apply (indexed_update_trace active n n x w).
      by apply realize_relative_pop. }
    have Hread := relative_exact (item_action fault) n header ListPayload items x w Hrow.
    have Hitem := item_exact fault i x w header ListPayload items.
    have Hwrite := relative_exact (λ j, erase_action fault fallible (cut_one j))
      n header ListPayload items x w Hrow.
    have Hchange := erase_exact fault fallible (cut_one i) x w header items.
    inversion 1 as [e last Hget|y mid e last Hget Hcall|y mid last Hget Hcall]; subst;
      apply Hread in Hget; apply (Hitem _ _ Hrow) in Hget as [Hget ->];
      rewrite /item_result in Hget; rewrite /pop_outcome /pop_cost /item_result.
    - destruct (at_index items i); first done. injection Hget as ->. by repeat split; left.
    - apply Hwrite in Hcall. apply (Hchange _ _ Hrow) in Hcall as [[Hbad _]|[Hfail [He ->]]];
        first done. injection He as ->. destruct (at_index items i); last done.
      split; first by right. done.
    - apply Hwrite in Hcall. apply (Hchange _ _ Hrow) in Hcall as [[_ ->]|[_ [Hbad _]]];
        last done. destruct (at_index items i); last done. split; first by left. done.
  Qed.

  Definition measured_exit (count : nat) (out : outcome Id) after :=
    match at_index items i with
    | None => count = 2 ∧ out = Raised fault ∧ after = w
    | Some y =>
        (count = 6 ∧ out = length_result (inspect_length limit fault changed y) ∧ after = changed) ∨
        (fallible = true ∧ count = 3 ∧ out = Raised fault ∧ after = w)
    end.

  Lemma measure_current y mid out after :
    measure_returned active y mid out after <->
    out = length_result (inspect_length limit fault mid y) ∧ after = mid.
  Proof.
    split.
    - intros (r & Hmeasure & ->). by apply (size_exact limit fault y mid) in Hmeasure as [-> ->].
    - intros [-> ->]. exists (inspect_length limit fault mid y). split; last done.
      by apply size_exact.
  Qed.
  Theorem measured_pop_exact count out after :
    measurement_run active n n x w count out after <-> measured_exit count out after.
  Proof.
    rewrite measurement_trace. split.
    - intros (steps & r & mid & Htrace & Hnext).
      apply relative_trace_exact in Htrace as (Hout & -> & ->).
      rewrite /pop_outcome /item_result in Hout. rewrite /measured_exit.
      rewrite /pop_cost /pop_after in Hnext.
      destruct (at_index items i) as [y|].
      + destruct Hout as [->|[Hfail ->]].
        * left. destruct Hnext as [-> Hmeasure]. split; first done. by apply measure_current.
        * right. by split.
      + have Hr : r = Raised fault by naive_solver. by subst r.
    - rewrite /measured_exit. destruct (at_index items i) as [y|] eqn:Hy.
      + intros [[-> [-> ->]]|[Hfail [-> [-> ->]]]].
        * exists 4, (Returned y), changed. split.
          { apply relative_trace_exact. rewrite /pop_outcome /item_result /pop_cost Hy.
            split; first by left. done. }
          split; first done. by apply measure_current.
        * exists 2, (Raised fault), w. split; last done.
          apply relative_trace_exact. rewrite /pop_cost Hy. split; first by right. done.
      + intros (-> & -> & ->). exists 1, (Raised fault), w. split; last done.
        apply relative_trace_exact. rewrite /pop_outcome /item_result /pop_cost Hy.
        split; first by left. done.
  Qed.

  Corollary measured_slots count out after :
    measurement_run active n n x w count out after -> slots after = slots w.
  Proof.
    rewrite measured_pop_exact /measured_exit. destruct (at_index items i).
    - by intros [[_ [_ ->]]|[_ [_ [_ ->]]]].
    - by intros [_ [_ ->]].
  Qed.
End Steps.
