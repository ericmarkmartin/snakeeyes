From caesium Require Import notation.
From SnakeEyes.Palladium Require Import Language Phases PhaseRuns StatementSlots WithTailRuns
  CatchHeap CatchLocal CaptureReport CaptureStatement CatchReport
  ClearContext ClearAfter BoundReport.
From SnakeEyes.CAPI Require Import NativeMachine NativePair NativeHistory NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CatchBindings CatchLocalHistory HelperSlots BinaryForward ContextBinding ContextCapture ClearBinding.

Section Setter.
  Variable ptr : pointers nat.
  Variable writer clear : addr.
  Local Notation setter := (clear_client (Aux:=list nat) ptr writer clear).
  Local Notation fn := (impl_client_set_context (fn_loc clear)).
  Local Notation args x := (pair_values (address_of ptr x) NULL_loc).

  Definition setter_history err σ τ :=
    match err with
    | None => τ = σ
    | Some x => helper_change fn (args x) σ τ
    end.

  Lemma after_getter_runs (r : reported_result nat) w log σ τ :
    setter_link writer clear σ ->
    match r.2.1 with
    | Some e => job_finishes (setter e) (((w,log),σ),None) tt τ
    | None => τ = (((w,log),σ),None)
    end <-> ∃ u, setter_history r.2.1 σ u ∧ τ = (((after_clear w r,log),u),None).
  Proof.
    intros Hlink. destruct r as [prior [[e|] x]].
    - exact (clear_client_runs ptr writer clear e w log σ None τ Hlink).
    - split; first by intros ->; exists σ. by intros (u & -> & ->).
  Qed.

  Lemma setter_choice err σ :
    capacity σ 1 -> ∃ u, setter_history err σ u.
  Proof.
    intros Hcap. destruct err as [e|]; last by exists σ.
    by apply pair_room; first apply (proj1 (set_context_forwards clear)).
  Qed.

  Lemma setter_preserved err σ τ : setter_history err σ τ -> preserved σ τ.
  Proof.
    destruct err as [e|]; last by intros ->; apply preserved_refl.
    apply (pair_preserved _ _ _ _ _ (proj1 (set_context_forwards clear))).
  Qed.
End Setter.

Section Trace.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable reader get writer clear : addr.
  Variable c : bound_case.
  Variable log : list nat.
  Variable σ : state.
  Hypothesis Hmethods : linked syms σ.
  Hypothesis Hgetter : context_link reader get σ.
  Hypothesis Hsetter : setter_link writer clear σ.
  Local Notation work := (catch_procedure ptr syms bound_code (bound_args c)).
  Local Notation start := ((unlinked,log),σ).
  Local Notation initial := (start,None).
  Local Notation final := (unlinked,bound_log c log).
  Local Notation outcome := (bound_after c,bound_log c log).
  Local Notation pending := (local_pending (bound_result c)).
  Local Notation action := (catch_effect ptr syms bound_names bound_source (bound_args c) start).
  Local Notation observer := (observe_job (context_client ptr reader get catch_fields) work).
  Definition unlink_client := clear_after observer (clear_client ptr writer clear).

  (* Keep both native histories. A getter returning NULL still
     releases a slot. Clearing the field still runs in that case. *)
  Theorem unlink_client_runs answer τ :
    job_finishes unlink_client initial answer τ <->
      answer = local_report c ∧ ∃ mid u v,
        action (bound_result c) (outcome,mid) ∧ field_history ptr get pending mid u ∧
        setter_history ptr clear pending u v ∧ τ = ((final,v),None).
  Proof.
    have Haction := catch_checked_runs ptr syms bound_names bound_source bound_code
      (bound_args c) start bound_checked.
    have Htrace := proj1 (bound_history ptr syms c log σ Hmethods).
    have Hread := λ r t, observed_history_runs ptr reader get _ _ _ _ _ _ _ r t Hgetter Haction Htrace.
    rewrite /unlink_client clear_after_finishes. split.
    - intros (z & Hr & Hnext).
      apply Hread in Hr as [-> (mid & u & Hact & Hx & ->)].
      destruct (Htrace _ _ _ Hact) as (_ & _ & Hp).
      have Hkeep := preserved_trans _ _ _ Hp (field_preserved ptr get pending _ _ Hx).
      apply (after_getter_runs ptr writer clear (local_report c) _ _ _ _
        (setter_stays _ _ _ _ Hsetter Hkeep)) in Hnext as (v & Hchange & ->).
      rewrite detached_context. split; first done. by exists mid,u,v.
    - intros [-> (mid & u & v & Hact & Hx & Hchange & ->)].
      destruct (Htrace _ _ _ Hact) as (_ & _ & Hp).
      have Hkeep := preserved_trans _ _ _ Hp (field_preserved ptr get pending _ _ Hx).
      exists ((outcome,u),None). split.
      + apply Hread. split; first done. by exists mid,u.
      + apply (after_getter_runs ptr writer clear (local_report c) _ _ _ _
          (setter_stays _ _ _ _ Hsetter Hkeep)).
        rewrite detached_context. by exists v.
  Qed.

  Lemma unlink_projects answer τ :
    job_finishes unlink_client initial answer τ ->
    job_finishes (unlink_local c) (unlinked,None) answer (erase τ.1,τ.2) ∧
      history_at σ (bound_log c log) τ.1.
  Proof.
    intros H. apply unlink_client_runs in H as [-> (mid & u & v & Hact & Hx & Hw & ->)].
    destruct (proj1 (bound_history ptr syms c log σ Hmethods) _ _ _ Hact) as (_ & _ & Hp).
    split; first by apply unlink_local_finishes.
    split; first done. eapply preserved_trans; first exact Hp.
    exact (preserved_trans _ _ _ (field_preserved ptr get pending mid u Hx)
      (setter_preserved ptr clear pending u v Hw)).
  Qed.

  Theorem unlink_realizes :
    capacity σ 1 ->
    ∃ τ, job_finishes unlink_client initial (local_report c) ((final,τ),None) ∧ preserved σ τ.
  Proof.
    intros Hcap.
    destruct (proj2 (bound_history ptr syms c log σ Hmethods) Hcap) as (mid & Hact & Hp).
    have Hroom := capacity_after _ _ _ Hp Hcap.
    destruct (field_choice ptr get pending mid Hroom) as (u & Hx).
    have Hu := field_preserved ptr get pending mid u Hx.
    destruct (setter_choice ptr clear pending u (capacity_after _ _ _ Hu Hroom)) as (v & Hw).
    exists v. split.
    - apply unlink_client_runs. split; first done. by exists mid,u,v.
    - exact (preserved_trans _ _ _ (preserved_trans _ _ _ Hp Hu)
        (setter_preserved ptr clear pending u v Hw)).
  Qed.
End Trace.
