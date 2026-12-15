From Stdlib Require Import ZArith.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Contract.
From SnakeEyes.Palladium Require Import Language Sequences ReturnUpdate ListEdits ListPop PopRules
  RelativeIndex RelativePop MeasuredUpdate PopTrace PopBootstrap PopObserved CaseAnalysis CaseTyping PopCases.

Section Cases.
  Context `{Countable Id}.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Local Notation observed := (measured_rows x y header target contents).
  Variable w : sequence_state Id.
  Hypothesis Hinitial : observed w items.

  Lemma edited_rows rows : observed (edit_state w x header rows) rows.
  Proof.
    rewrite /measured_rows /current_list /published_row /objects /object_at /=.
    rewrite !lookup_insert_eq. split; first done. intros Hne.
    rewrite !lookup_insert_ne; try done. by apply Hinitial.
  Qed.

  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable n : Z.
  Local Notation report := (pop_report x y limit fault header target contents (slots w) fail items n).
  Local Notation i := (pop_index (length items) n).
  Local Notation cost := (pop_cost items i).
  Local Notation changed := (edit_state w x header (without_item items i)).
  Local Notation active := (relative_model limit fault fail).
  Local Notation run := (measurement_run active n n x w).

  (* Every reported pair is witnessed by an actual terminating run.
     This is a converse for this particular effect model, where an
     enabled rollback is a possible transition. *)
  Theorem pop_report_realized paths out rows :
    report = Some paths -> (out,rows) ∈ paths ->
    ∃ count after, run count out after ∧ observed after rows.
  Proof.
    have Hrow := proj1 (proj1 Hinitial).
    rewrite /pop_report.
    destruct (chain_cases (select_measurement x y) (pop_cases fault fail items n))
      as [raw|] eqn:Hrun; last done. intros [= <-] Hin.
    apply list_elem_of_fmap in Hin as ([q xs] & [= -> ->] & Hraw).
    apply (case_origin _ _ _ _ Hrun) in Hraw as (r & rows & results & Hcase & Hstep & Hin).
    apply pop_cases_exact in Hcase as [Hpop ->]. destruct r as [z|e].
    - destruct (select_measurement_exact _ _ _ _ _ Hstep) as (subject & -> & <-).
      rewrite elem_of_cons elem_of_nil in Hin. destruct Hin as [[= -> ->]|[]].
      exists (cost (Returned (source_of x y subject)) + 2), changed.
      split; last apply edited_rows. apply measurement_trace.
      exists (cost (Returned (source_of x y subject))), (Returned (source_of x y subject)), changed.
      split.
      + apply (relative_trace_exact limit fault fail x w header items n Hrow). done.
      + split; first done. apply measure_current. split; last done.
        exact (eq_sym (project_exact x y limit fault header target contents (slots w)
          changed _ (Returned subject) eq_refl (edited_rows _))).
    - injection Hstep as <-. rewrite elem_of_cons elem_of_nil in Hin. destruct Hin as [[= -> ->]|[]].
      exists (cost (Raised e) + 1), w. split; last done. apply measurement_trace.
      exists (cost (Raised e)), (Raised e), w. split; last done.
      apply (relative_trace_exact limit fault fail x w header items n Hrow). done.
  Qed.

  Corollary check_pop_counterexample paths test :
    report = Some paths -> check_cases test report = false ->
    ∃ count after out rows, run count out after ∧ observed after rows ∧ test out rows = false.
  Proof.
    intros Hrun. rewrite Hrun. intros Htest.
    destruct (check_cases_counterexample _ _ Htest) as (out & rows & Hin & Hbad).
    destruct (pop_report_realized _ _ _ Hrun Hin) as (count & after & Hexec & Hrows).
    by exists count, after, out, rows.
  Qed.
End Cases.
