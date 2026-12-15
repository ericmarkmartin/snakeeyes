From Stdlib Require Import ZArith ssreflect.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed SequenceStorage.
From SnakeEyes.Palladium Require Import Language Sequences ReturnUpdate ListPop
  PopObserved CaseAnalysis CaseTyping.

Inductive measure_target := MeasureReceiver | MeasureOther.

Section Pop.
  Context {Id : Type}.
  Variable fault : Id.
  Variable fallible : bool.
  Variable items : list Id.
  Variable n : Z.
  Local Notation i := (pop_index (length items) n).
  Local Notation shorter := (without_item items i).

  (* A missed read does not call the update. A successful read can
     reach the rollback case exactly when the update is fallible. *)
  Definition pop_cases : cases Id Id (list Id) :=
    match at_index items i with
    | None => [(Raised fault,items)]
    | Some z => (Returned z,shorter) :: if fallible then [(Raised fault,items)] else []
    end.

  Lemma pop_cases_exact r rows :
    (r,rows) ∈ pop_cases <->
    pop_outcome fault fallible items i r ∧ rows = after_update items shorter r.
  Proof.
    rewrite /pop_cases /pop_outcome /item_result.
    destruct (at_index items i), fallible, r; simpl;
      rewrite !elem_of_cons elem_of_nil; naive_solver.
  Qed.
End Pop.

Section Visit.
  Context `{Countable Id}.
  Variable x y : Id.

  Definition select_measurement (z : Id) (rows : list Id)
      : option (cases measure_target Id (list Id)) :=
    if decide (z = x) then Some [(Returned MeasureReceiver,rows)]
    else if decide (z = y) then Some [(Returned MeasureOther,rows)] else None.

  Definition source_of subject := match subject with MeasureReceiver => x | MeasureOther => y end.

  Lemma select_measurement_exact z rows paths :
    select_measurement z rows = Some paths ->
    ∃ subject, paths = [(Returned subject,rows)] ∧ source_of subject = z.
  Proof.
    rewrite /select_measurement. case_decide.
    - intros [= <-]. by exists MeasureReceiver.
    - case_decide; last done. intros [= <-]. by exists MeasureOther.
  Qed.

  Variable limit : Z.
  Variable fault : Id.
  Variable header target : sequence_header Id.
  Variable contents : list Id.
  Variable methods : gmap Id length_slot.

  Definition current_length subject w :=
    length_result (inspect_length limit fault w (source_of subject)).

  Definition predicted_length subject rows :=
    if decide (source_of subject = x) then row_length limit fault methods header rows
    else row_length limit fault methods target contents.

  Definition project_case (p : api_result measure_target Id * list Id) :=
    (case_result predicted_length p.2 p.1,p.2).

  (* If the identity is unknown, analysis declines the measurement.
     No slot proof for an unreachable continuation is required. *)
  Definition pop_report fallible items n : option (cases Z Id (list Id)) :=
    fmap (M := option) (fmap project_case)
      (chain_cases select_measurement (pop_cases fault fallible items n)).

  Lemma project_exact w rows r :
    slots w = methods ->
    measured_rows x y header target contents w rows ->
    case_result current_length w r = case_result predicted_length rows r.
  Proof.
    intros Hmethods [Hx Hy]. destruct r as [subject|]; last done.
    rewrite /case_result /current_length /predicted_length -Hmethods.
    destruct (decide (source_of subject = x)) as [->|Hne]; first by apply inspect_row.
    destruct subject; first done. apply inspect_row. apply Hy. by intros ->.
  Qed.
End Visit.
