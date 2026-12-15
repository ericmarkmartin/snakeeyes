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

From SnakeEyes.Palladium Require Import PopPosition PopPositionCases PopCases PopCaseSafety PopSafety.

Section Stored.
  Context `{Countable Id}.
  Variable x y : Id.
  Variable header target : sequence_header Id.
  Variable pre post contents : list Id.
  Variable limit : Z.
  Variable fault : Id.
  Variable methods : gmap Id length_slot.
  Variable w : sequence_world Id.
  Variable n : Z.
  Local Notation selected := (selected_row x y header target pre post contents).
  Local Notation count := (Z.of_nat (length selected.2)).
  Local Notation items := (pre ++ y :: post).
  Local Notation remaining := (pre ++ post).
  Local Notation active := (relative_model limit fault false).
  Local Notation program := (Callee (Running [x] (relative_pop n)) (ReturnLength 0)).
  Local Notation start := (SequenceState w methods).
  Local Notation final := (SequenceState (changed_world x header pre post w) methods).

  (* The checker result and the terminating witness use the complete
     world, including every row unrelated to this operation. *)
  Definition position_execution :=
    adequate (Λ := linked_machine active) NotStuck program (inl ((start,None),None))
      (caller_exit objects (λ out σ, out = Returned count ∧ σ.1 = final ∧
        measured_rows x y header target contents σ.1 remaining)) ∧
    measurement_run active n n x start 6 (Returned count) final.

  Definition positionΣ : gFunctors :=
    #[invΣ; sequencesΣ Id; ghost_varΣ bool;
      ghost_varΣ (machine_state (result_world (sequence_state Id) Id) Id);
      ghost_varΣ (machine_state (sequence_state Id) Id)].

  (* Keep the two post-states distinct even when the length operation
     and the deletion can both raise the same exception. The converse
     in the last clause is for the abstract machine. A concrete
     allocator need not realize every abstract choice. *)
  Definition method_exit (fail : bool) (commit : nat -> Prop) (rollback : nat)
      (result : outcome Id) steps out after :=
    (commit steps ∧ out = result ∧ after = final) ∨
    (fail = true ∧ steps = rollback ∧ out = Raised fault ∧ after = start).

  Definition method_behavior (fail : bool) body commit rollback (result : outcome Id) :=
    let m := relative_model limit fault fail in
    let call := Callee (Running [x] body) (ReturnLength 0) in
    pop_report x y limit fault header target contents methods fail items n =
      Some ((result,remaining) :: if fail then [(Raised fault,items)] else []) ∧
    adequate (Λ := linked_machine m) NotStuck call (inl ((start,None),None))
      (caller_exit objects (λ out σ,
        (out = result ∧ σ.1 = final ∧ measured_rows x y header target contents σ.1 remaining) ∨
        (fail = true ∧ out = Raised fault ∧ σ.1 = start ∧
          measured_rows x y header target contents σ.1 items))) ∧
    (∀ k out after, linked_run m call (inl ((start,None),None)) k out (after,pending_error out) <->
      method_exit fail commit rollback result k out after).

  Local Notation result := (row_length limit fault methods selected.1 selected.2).

  (* The same state and result report works with different object
     programs. Their type derivations and execution times may differ. *)
  Theorem checked_method fail body commit rollback :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    (∀ γ η δ, object_typed (Σ := positionΣ) (relative_model limit fault fail)
      γ δ objects (sequence_extra fault γ η)
      (initial γ η x header ListPayload items None) [] body
      (update_post x header items (without_item items (pop_index (length items) n))
        (pop_outcome fault fail items (pop_index (length items) n)) γ η None)) ->
    (∀ k out after, linked_run (relative_model limit fault fail)
      (Callee (Running [x] body) (ReturnLength 0)) (inl ((start,None),None))
      k out (after,pending_error out) <->
      method_exit fail commit rollback (length_result (inspect_length limit fault final y))
        k out after) ->
    method_behavior fail body commit rollback result.
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex Hbody Hexact.
    have Hreport := position_report x y header target pre post contents limit fault methods
      fail n Hindex.
    have Hrow := selected_payload x y header target pre post contents w Hy.
    have Hseen : current_list final y selected.1 selected.2.
    { split; first done. exact (put_consistent w x header (Published ListPayload remaining)
        Hconsistent _ _ _ Hrow). }
    rewrite (inspect_row limit fault final _ _ _ Hseen) in Hexact.
    split; first done. split; last done.
    eapply linked_observation.
    - apply (method_report_safe methods x y header target items contents limit fault fail n
        positionΣ w body _ (method_exit fail commit rollback result)
        Hclosed Hconsistent Hx Hy Hfault Hreport Hbody).
      intros k out after Hrun. apply Hexact in Hrun. split; last done.
      by destruct Hrun as [(_ & _ & ->)|(_ & _ & _ & ->)].
    - intros k out after Hrun (_ & (rows & _ & Hrows) & _).
      have Hactual : payloads (storage after) !! x = Some (header, Published ListPayload rows)
        by exact (proj1 (proj1 Hrows)).
      destruct (proj1 (Hexact _ _ _) Hrun) as [(_ & -> & ->)|(-> & _ & -> & ->)].
      + rewrite /changed_world /put_payload /= lookup_insert_eq in Hactual.
        injection Hactual as <-. by left.
      + cbn [storage] in Hactual. rewrite Hx in Hactual. injection Hactual as <-. by right.
  Qed.

  Definition position_behavior fail :=
    method_behavior fail (relative_pop n) (λ k, k = 6) 3.

  Theorem checked_behavior fail :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    position_behavior fail result.
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex.
    apply checked_method; try done.
    - intros γ η δ.
      exact (relative_pop_typed limit fault fail x header items n positionΣ None γ η δ).
    - intros k out after.
      have Htrace := measured_pop_exact limit fault fail x start header items n Hx k out after.
      rewrite /measured_exit Hindex position_index remove_position in Htrace. exact Htrace.
  Qed.

  Corollary stored_behavior fail :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    methods !! sequence_class selected.1 = Some StoredLength ->
    (count ≤ limit)%Z -> position_behavior fail (Returned count).
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex Hmethod Hbound.
    have Hchecked := checked_behavior fail Hclosed Hconsistent Hx Hy Hfault Hindex.
    by rewrite /row_length Hmethod checked_value in Hchecked.
  Qed.

  Theorem checked_position :
    heap_closed (sequence_heap w) -> consistent w ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    (x ≠ y -> payloads w !! y = Some (target, Published ListPayload contents)) ->
    live (sequence_heap w) fault ->
    pop_index (length items) n = Z.of_nat (length pre) ->
    methods !! sequence_class selected.1 = Some StoredLength ->
    (count ≤ limit)%Z -> position_execution.
  Proof.
    intros Hclosed Hconsistent Hx Hy Hfault Hindex Hmethod Hbound.
    destruct (stored_behavior false Hclosed Hconsistent Hx Hy Hfault Hindex Hmethod Hbound)
      as (_ & Hsafe & Hexact).
    split.
    - eapply linked_observation; first exact Hsafe.
      by intros k out after _ [Hok|[Hbad _]].
    - apply Hexact. by left.
  Qed.
End Stored.
