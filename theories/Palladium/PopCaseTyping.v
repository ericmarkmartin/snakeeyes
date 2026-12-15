From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnTyping ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop
  PopMeasurement PopObserved Refinement CaseAnalysis CaseTyping PopCases.

Section Check.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id),
    !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable fallible : bool.
  Variable γ : object_names.
  Variable η δ ε : gname.
  Local Notation active := (relative_model limit fault fallible).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Local Notation linked := (linked_typed active γ δ ε objects aux).
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Variable n : Z.
  Local Notation source := (pop_cases fault fallible items n).
  Local Notation visit := (select_measurement x y).
  Local Notation resolve := (current_length x y limit fault).
  Local Notation saved := (other_payload γ η x y target contents).
  Local Notation owns := (λ rows, both_payloads γ η x y target contents header rows None).
  Local Notation start := (initial γ η x header ListPayload items None).
  Local Notation post := (case_post owns resolve).

  Lemma measure_cases :
    caller_cases active γ ε objects aux owns resolve visit source (ReturnLength 0).
  Proof.
    intros z rows paths _ Hstep.
    destruct (select_measurement_exact _ _ _ _ _ Hstep) as (subject & -> & <-).
    exists [(source_of x y subject,λ w _, owns rows w)].
    split; first done. split.
    - eapply typed_post; first by eapply current_measurement.
      intros w out. rewrite /evidence big_sepL_singleton /=.
      iIntros "[%Hout Hrows]". iExists (Returned subject), rows. iFrame "Hrows".
      iPureIntro. split; last done. by apply elem_of_cons; left.
    - intros w. rewrite /evidence big_sepL_singleton /=. by iIntros "$ $".
  Qed.

  (* The input owns one row in the self case and two rows otherwise.
     The same derivation handles misses, rollback and measurement errors. *)
  Theorem link_pop_cases body paths :
    object_typed active γ δ objects aux start [] body
      (update_post x header items (without_item items (pop_index (length items) n))
        (pop_outcome fault fallible items (pop_index (length items) n)) γ η None) ->
    chain_cases visit source = Some paths ->
    linked (with_resource saved start) body (ReturnLength 0) (post paths).
  Proof.
    intros Hbody Hrun.
    eapply (chain_typed active γ δ ε objects aux owns resolve visit _ _ _ _ source paths);
      [done| | |apply measure_cases|exact Hrun].
    - by eapply object_frame; [done|exact Hbody].
    - iIntros (w r) "[[%Hout Hrow] HR]".
      iExists (after_update items (without_item items (pop_index (length items) n)) r).
      iSplit; last by iFrame. iPureIntro. by apply pop_cases_exact.
  Qed.

  Theorem pop_cases_typed paths :
    chain_cases visit source = Some paths ->
    linked (with_resource saved start) (relative_pop n) (ReturnLength 0) (post paths).
  Proof.
    apply link_pop_cases.
    exact (relative_pop_typed limit fault fallible x header items n Σ None γ η δ).
  Qed.

  Lemma observe_cases paths w out :
    graph_runtime objects γ id aux w (pending_error out) -∗ post paths w out -∗
    ⌜∃ rows, (out,rows) ∈ (project_case x y limit fault header target contents (slots w) <$> paths) ∧
      measured_rows x y header target contents w rows⌝.
  Proof.
    iIntros "Hw H". iDestruct "H" as (r rows [Hin Hout]) "Hrows".
    iDestruct (observe_both with "Hw Hrows") as %Hrows.
    iPureIntro. exists rows. split; last done.
    apply list_elem_of_fmap. exists (r,rows). split; last done.
    rewrite Hout /project_case /=.
    by rewrite (project_exact x y limit fault header target contents (slots w) w rows r eq_refl Hrows).
  Qed.
End Check.
