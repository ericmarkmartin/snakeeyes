From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Errors ExceptionFields.
From SnakeEyes.Palladium Require Import Language Phases PhaseRuns StatementSlots ManagerJobs WithTailRuns
  CatchHeap CatchProgram CaptureReport CaptureStatement CatchReport.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.Fields Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection
  CatchBindings CatchRetains CatchVerification UnarySlot UnaryForward ContextBinding.

Section Trace.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable client api : addr.
  Local Notation checker := (context_client (Aux:=list nat) ptr client api catch_fields).
  Local Notation fn := (impl_client_context (fn_loc api)).

  (* On a successful statement there is no pending exception and
     the C getter is skipped. An empty stored context after a failure
     still means that the getter ran and released one pointer slot. *)
  Definition field_history err σ τ :=
    match err with
    | None => τ = σ
    | Some e => unary_change fn (address_of ptr e) σ τ
    end.

  Lemma context_after w log σ err packet τ :
    context_link client api σ ->
    job_finishes (capture_field_job checker) (((w,log),σ),err) packet τ <->
      packet = capture_packet catch_fields (Link ContextLink) w err ∧
      ∃ u, field_history err σ u ∧ τ = (((w,log),u),None).
  Proof.
    intros Hlink. destruct packet as [v x]. rewrite capture_finishes. cbn [fst snd].
    destruct err as [e|].
    - rewrite (context_runs ptr client api catch_fields _ _ _ _ _ _ _ Hlink).
      split.
      + intros [-> [-> H]]. done.
      + intros [[= -> ->] H]. done.
    - split.
      + intros [-> [-> ->]]. split; first done. by exists σ.
      + by intros [[= -> ->] (u & -> & ->)].
  Qed.

  Lemma field_preserved err σ τ : field_history err σ τ -> preserved σ τ.
  Proof.
    destruct err as [e|]; last by intros ->; apply preserved_refl.
    apply (unary_preserved _ _ _ _ (proj1 (context_forwards api))).
  Qed.

  Lemma field_choice err σ :
    capacity σ 1 -> ∃ u, field_history err σ u.
  Proof.
    intros Hcapacity. destruct err as [e|]; last by exists σ.
    destruct Hcapacity as [a Hspace].
    destruct (fresh_ids σ.(st_heap).(hs_allocs)) as (i & j & Hi & _).
    have Hlayout := proj1 (context_forwards api).
    have Hroom := pointer_room σ _ _ i a Hspace Hi (proj1 Hspace)
      (Z.le_refl _) ltac:(lia).
    destruct (unary_reserve _ (address_of ptr e) _ _ _ Hlayout Hroom) as (hs & Hslot).
    destruct (unary_access _ _ _ _ _ Hlayout Hslot) as (_ & _ & u & Hrelease & _).
    exists u. eexists _,hs. done.
  Qed.

  Lemma observed_history_runs
      (work : sequential_job (machine_state catch_memory nat) (local_result nat nat nat))
      log σ action reply w log' answer τ :
    context_link client api σ ->
    job_effect work ((unlinked,log),σ) None action local_pending ->
    (∀ r v u, action r (v,u) -> r = reply ∧ v = (w,log') ∧ preserved σ u) ->
    job_finishes (observe_job checker work) (((unlinked,log),σ),None) answer τ <->
      answer = (reply,capture_packet catch_fields (Link ContextLink) w (local_pending reply)) ∧
      ∃ mid u, action reply ((w,log'),mid) ∧ field_history (local_pending reply) mid u ∧
        τ = (((w,log'),u),None).
  Proof.
    intros Hgetter Hwork Htrace. destruct answer as [r p]. rewrite observe_finishes. split.
    - intros (v & Hr & Hp).
      apply Hwork in Hr as ([t mid] & Hact & ->).
      destruct (Htrace _ _ _ Hact) as [-> [-> Hpres]].
      apply (context_after _ _ _ _ _ _ (context_stays _ _ _ _ Hgetter Hpres)) in Hp
        as [-> (u & Hs & ->)]. split; first done. by exists mid,u.
    - intros [[= -> ->] (mid & u & Hact & Hs & ->)].
      destruct (Htrace _ _ _ Hact) as (_ & _ & Hpres).
      exists (((w,log'),mid),local_pending reply). split.
      + apply Hwork. by exists ((w,log'),mid).
      + apply (context_after _ _ _ _ _ _ (context_stays _ _ _ _ Hgetter Hpres)).
        split; first done. by exists u.
  Qed.

  Variable c : catch_case.
  Variable log : list nat.
  Variable σ : state.
  Hypothesis Hmethods : linked syms σ.
  Hypothesis Hgetter : context_link client api σ.
  Local Notation start := ((unlinked,log),σ).
  Local Notation initial := (start,None).
  Local Notation final := (catch_after c,catch_log c log).
  Local Notation pending := (local_pending (catch_result c)).
  Local Notation action := (catch_concrete ptr syms (catch_args c) start).
  Definition capture_client := observe_job checker (catch_generated ptr syms (catch_args c)).

  Theorem capture_client_runs answer τ :
    job_finishes capture_client initial answer τ <->
      answer = catch_report c ∧ ∃ mid u,
        action (catch_result c) (final,mid) ∧ field_history pending mid u ∧
        τ = ((final,u),None).
  Proof.
    exact (observed_history_runs _ _ _ _ _ _ _ _ _ Hgetter
      (catch_generated_runs ptr syms c start) (proj1 (catch_history ptr syms c log σ Hmethods))).
  Qed.

  Theorem capture_projects answer τ :
    job_finishes capture_client initial answer τ ->
    job_finishes (reporting c) (unlinked,None) answer (erase τ.1,τ.2) ∧
      history_at σ (catch_log c log) τ.1.
  Proof.
    intros H. apply capture_client_runs in H as [-> (mid & u & Hact & Hfield & ->)].
    destruct (proj1 (catch_history ptr syms c log σ Hmethods) _ _ _ Hact) as (_ & _ & Hp).
    split; first by apply reporting_finishes.
    split; first done. eapply preserved_trans; [exact Hp|by apply (field_preserved pending)].
  Qed.

  Theorem capture_realizes :
    capacity σ 1 ->
    ∃ τ, job_finishes capture_client initial (catch_report c) ((final,τ),None) ∧ preserved σ τ.
  Proof.
    intros Hcapacity.
    destruct (proj2 (catch_history ptr syms c log σ Hmethods)
      (capacity_down _ _ _ (catch_space_limit c) Hcapacity)) as (mid & Hact & Hp).
    destruct (field_choice pending _ (capacity_after _ _ _ Hp Hcapacity)) as (u & Hfield).
    exists u. split.
    - apply capture_client_runs. split; first done. by exists mid,u.
    - eapply preserved_trans; [exact Hp|by apply (field_preserved pending)].
  Qed.
End Trace.
