From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  ReturnObject ReturnTyping ReturnUpdate FrameTyping Framing FramedReturn ListPop RelativeIndex RelativePop.
From SnakeEyes.Iris Require Import RootList.
From SnakeEyes.Palladium Require Import Identity PairOperations PairBootstrap Initialization
  FrameLink FrameSafety PopMeasurement ListEdits MeasuredUpdate PopTrace.
From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import Safety FrameBounds FrameExecution PopObserved PopBootstrap.

From SnakeEyes.Palladium Require Import CaseAnalysis CaseTyping PopCases PopCaseTyping PopSafety PopWorld.

Section Safety.
  Context `{Countable Id}.
  Variable h : object_heap Id.
  Variable methods : gmap Id length_slot.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable items contents : list Id.
  Local Notation valid z hd xs := (object_at h z (sequence_record hd (Published ListPayload xs))).
  Variable limit : Z.
  Variable fault : Id.
  Variable fail : bool.
  Variable n : Z.
  Local Notation active := (relative_model limit fault fail).
  Local Notation start := (nested_start h methods x y header target items contents).
  Local Notation program := (Callee (Running [x] (relative_pop n)) (ReturnLength 0)).
  Local Notation report := (pop_report x y limit fault header target contents methods fail items n).
  Local Notation projection table := (project_case x y limit fault header target contents table).

  Definition satisfies_cases (paths : cases Z Id (list Id))
      out (σ : machine_state (sequence_state Id) Id) :=
    ∃ rows, (out,rows) ∈ paths ∧ measured_rows x y header target contents σ.1 rows.

  Definition world_report_result before paths out (σ : machine_state (sequence_state Id) Id) :=
    slots σ.1 = methods ∧ satisfies_cases paths out σ ∧
    ∃ count, measured_exit limit fault fail x before header items n count out σ.1.

  Definition report_result := world_report_result start.

  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ bool, !ghost_varG Σ (machine_state (result_world (sequence_state Id) Id) Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.

  (* The executable report is independent of the implementation of
     the object-returning frame. Its typing proof supplies the possible
     rows. A trace lemma can additionally record implementation costs. *)
  Theorem method_report_safe before body paths
      (trace : nat -> outcome Id -> sequence_state Id -> Prop) :
    heap_closed (sequence_heap before) -> consistent before ->
    payloads before !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads before !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap before) fault -> report = Some paths ->
    (∀ γ η δ, object_typed (Σ := Σ) active γ δ objects (sequence_extra fault γ η)
      (initial γ η x header ListPayload items None) [] body
      (update_post x header items (without_item items (pop_index (length items) n))
        (pop_outcome fault fail items (pop_index (length items) n)) γ η None)) ->
    (∀ k out after, linked_run active (Callee (Running [x] body) (ReturnLength 0))
      (inl ((SequenceState before methods,None),None)) k out (after,pending_error out) ->
      slots after = methods ∧ trace k out after) ->
    adequate (Λ := linked_machine active) NotStuck (Callee (Running [x] body) (ReturnLength 0))
      (inl ((SequenceState before methods,None),None))
      (caller_exit objects (λ out σ, slots σ.1 = methods ∧ satisfies_cases paths out σ ∧
        ∃ count, trace count out σ.1)).
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault. rewrite /pop_report.
    destruct (chain_cases (select_measurement x y) (pop_cases fault fail items n))
      as [raw|] eqn:Hrun; last done. intros [= <-] Hbody Htrace.
    eapply linked_observation with (Φ := λ out σ, satisfies_cases (projection (slots σ.1) <$> raw) out σ).
    - apply (linked_state_adequacy active objects Σ).
      iIntros (δ ε).
      iMod (bootstrap_world before methods x y header target items contents fault Σ
        Hclosed Hconsistent Hx Hy Hfault)
        as (γ η) "(Hroots & Hw & Henv)".
      iModIntro. iExists γ, (sequence_extra fault γ η),
        (with_resource (other_payload γ η x y target contents)
          (initial γ η x header ListPayload items None)),
        (case_post (λ rows, both_payloads γ η x y target contents header rows None)
          (current_length x y limit fault) raw).
      iFrame "Hroots Hw Henv". iSplit; first done.
      iSplit; first by iPureIntro; eapply link_pop_cases; [apply Hbody|].
      iIntros (after out) "Hw HQ". by iApply (observe_cases with "Hw HQ").
    - intros k out w Hexec Hpost.
      destruct (Htrace k out w Hexec) as [Hslots Hcost].
      split; first done. split; first by rewrite /= -Hslots.
      by exists k.
  Qed.

  Theorem world_report_safe before paths :
    heap_closed (sequence_heap before) -> consistent before ->
    payloads before !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads before !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap before) fault -> report = Some paths ->
    adequate (Λ := linked_machine active) NotStuck program (inl ((SequenceState before methods,None),None))
      (caller_exit objects (world_report_result (SequenceState before methods) paths)).
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hreport.
    apply (method_report_safe before (relative_pop n) paths
      (measured_exit limit fault fail x (SequenceState before methods) header items n)
      Hclosed Hconsistent Hx Hy Hfault Hreport).
    - intros γ η δ.
      exact (relative_pop_typed limit fault fail x header items n Σ None γ η δ).
    - intros k out after Hrun. split.
      + exact (measured_slots limit fault fail x (SequenceState before methods) header items n Hx k out after Hrun).
      + by apply measured_pop_exact.
  Qed.

  Theorem pop_report_safe paths :
    heap_closed h -> valid x header items -> (x ≠ y -> valid y target contents) ->
    live h fault -> report = Some paths ->
    adequate (Λ := linked_machine active) NotStuck program (inl ((start,None),None))
      (caller_exit objects (report_result paths)).
  Proof.
    intros Hclosed Hx Hy Hfault Hreport.
    apply (world_report_safe (storage start) paths Hclosed).
    - by apply nested_consistent.
    - apply outer_start.
    - apply nested_other.
    - done.
    - done.
  Qed.

  Corollary check_pop_sound test :
    heap_closed h -> valid x header items -> (x ≠ y -> valid y target contents) ->
    live h fault -> check_cases test report = true ->
    adequate (Λ := linked_machine active) NotStuck program (inl ((start,None),None))
      (caller_exit objects (λ out σ, ∃ rows, test out rows = true ∧
        measured_rows x y header target contents σ.1 rows)).
  Proof.
    intros Hclosed Hx Hy Hfault Htest.
    destruct (check_cases_sound _ _ Htest) as (paths & Hrun & Hall).
    eapply linked_observation; first exact (pop_report_safe paths Hclosed Hx Hy Hfault Hrun).
    intros k out w _ (_ & (rows & Hin & Hrows) & _).
    exists rows. split; last done. by apply Hall.
  Qed.
End Safety.
