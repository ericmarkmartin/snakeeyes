From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch ExceptionStack GILState.
From SnakeEyes.Iris Require Import ThreadIdentity Threads ThreadRegistry GILScopes GILState.

(* An instance of the automatic-state model where we observe the scheduler.
   The domain policy, successful waits and clearing effects are parameters.
   A binding with a richer world must also implement the object operations. *)
Section Registration.
  Context {I : Type} `{Countable Native, Countable T, Countable D}.
  Local Notation machine := (schedule Native T I D).
  Variable domain : I -> D.
  Variable main : I.
  Variable status : run_status.
  Variable wait clear : worker_id Native -> T -> machine -> machine -> Prop.

  Definition scheduler_gil : gil_model machine Native T I D :=
    GILModel domain main id (λ _, status) (λ _ _, True)
      (λ w t s created, created = bind_thread s t w main) wait clear.

  Context `{!ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ nat (handler_stack (worker_id Native * gil_mode T))}.
  Implicit Types (γ : schedule_names) (κ : gname) (w : worker_id Native) (s : machine)
    (ctx : auto_context T) (t : T) (older : list (gil_mode T)).

  Definition mode_ticket γ w (mode : gil_mode T) : iProp Σ :=
    match mode with
    | NoAssociation => worker_ticket γ w (@WorkerDetached T)
    | SavedAssociation t => (worker_ticket γ w (@WorkerDetached T) ∗ state_ticket γ t w main)%I
    | CurrentAssociation t => running_ticket domain γ w t main
    end.

  Definition scheduler_runtime γ w ctx s : iProp Σ :=
    (⌜consistent_scopes ctx⌝ ∗ scheduler_store domain γ s ∗ mode_ticket γ w (association ctx))%I.

  Definition scoped_scheduler γ κ w :=
    auto_state w κ (scheduler_runtime γ w).

  Lemma schedule_valid γ κ w ctx s :
    outside_finalization status ->
    scoped_scheduler γ κ w ctx s -∗ ⌜auto_valid scheduler_gil w ctx s⌝.
  Proof.
    iIntros (Hstatus) "(_ & %Hctx & Hs & Hmode)".
    iAssert ⌜coherent_schedule domain s⌝%I as %Hcoherent; first by iDestruct "Hs" as "[$ _]".
    iSplit; first done. iSplit; first done.
    destruct (association ctx) as [|t|t] eqn:Hmode.
    - iApply (worker_lookup with "Hs Hmode").
    - iDestruct "Hmode" as "[Hw Ht]".
      iDestruct (worker_lookup with "Hs Hw") as %Hw.
      iDestruct (state_lookup with "Hs Ht") as %Ht. done.
    - iApply (running_lookup with "Hs Hmode").
  Qed.

  (* A successful wait hands back a free domain. The worker, registration
     and outstanding scopes remain framed across any interference. *)
  Definition after_wait γ w t s : iProp Σ :=
    (scheduler_store domain γ s ==∗ ∃ ready, ⌜wait w t s ready⌝ ∗
      scheduler_store domain γ ready ∗ domain_ticket γ (domain main) (None : option T))%I.

  Lemma attach_after_wait γ w t s :
    outside_finalization status ->
    scheduler_store domain γ s -∗ worker_ticket γ w (@WorkerDetached T) -∗
    state_ticket γ t w main -∗ after_wait γ w t s ==∗
    ∃ after, ⌜wait_and_attach scheduler_gil w t s after⌝ ∗
      scheduler_store domain γ after ∗ running_ticket domain γ w t main.
  Proof.
    iIntros (Hstatus) "Hs Hw Ht Hwait".
    iMod ("Hwait" with "Hs") as (ready Hwait) "[Hs Hd]".
    iAssert ⌜coherent_schedule domain ready⌝%I as %Hcoherent; first by iDestruct "Hs" as "[$ _]".
    iMod (attach_worker _ _ _ status with "Hs Hw Ht Hd") as "(Hs & Hrun & %Hacquire)"; first done.
    iModIntro. iExists _. iFrame. iPureIntro. by exists ready.
  Qed.

  Lemma record_entry γ κ w ctx t s after :
    auto_valid scheduler_gil w ctx s -> automatic_entry scheduler_gil w ctx s t after ->
    consistent_scopes (entered_scope ctx t) ->
    scope_control κ w ctx -∗ scheduler_store domain γ after -∗
    running_ticket domain γ w t main ==∗
    ⌜ensure_step scheduler_gil w ctx s t after⌝ ∗ scope_ticket κ w ctx ∗
      scoped_scheduler γ κ w (entered_scope ctx t) after.
  Proof.
    iIntros (Hbefore Hstep Hconsistent) "Hc Hs Hrun".
    iMod (enter_control _ _ _ t with "Hc") as "[Hc Hticket]".
    iAssert (scoped_scheduler γ κ w (entered_scope ctx t) after)
      with "[Hc Hs Hrun]" as "H"; first by iFrame.
    iDestruct (schedule_valid with "H") as %Hafter; first exact (proj1 (proj1 Hbefore)).
    iModIntro. by iFrame.
  Qed.

  Local Notation initial := (AutoContext (@NoAssociation T) []).

  Lemma enter_automatic γ κ w t s :
    outside_finalization status -> thread_homes s !! t = None ->
    scoped_scheduler γ κ w initial s -∗ after_wait γ w t (bind_thread s t w main) ==∗
    ∃ after, ⌜ensure_step scheduler_gil w initial s t after⌝ ∗ scope_ticket κ w initial ∗
      scoped_scheduler γ κ w (entered_scope initial t) after.
  Proof.
    iIntros (Hstatus Hfresh) "H Hwait".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iDestruct "H" as "(Hc & _ & Hs & Hw)".
    iMod (register_state _ _ _ status t w main WorkerDetached with "Hs Hw")
      as "(Hs & Hw & Ht & _)"; [done|done|discriminate|].
    iAssert ⌜coherent_schedule domain (bind_thread s t w main)⌝%I as %Hcreated;
      first by iDestruct "Hs" as "[$ _]".
    iMod (attach_after_wait with "Hs Hw Ht Hwait") as (after Hattach) "[Hs Hrun]"; first done.
    iExists after. iApply (record_entry with "Hc Hs Hrun"); [done| |done].
    by exists (bind_thread s t w main).
  Qed.

  Lemma enter_saved γ κ w t older s :
    let prior := AutoContext (SavedAssociation t) older in
    outside_finalization status ->
    scoped_scheduler γ κ w prior s -∗ after_wait γ w t s ==∗
    ∃ after, ⌜ensure_step scheduler_gil w prior s t after⌝ ∗ scope_ticket κ w prior ∗
      scoped_scheduler γ κ w (entered_scope prior t) after.
  Proof.
    iIntros (prior Hstatus) "H Hwait".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iDestruct "H" as "(Hc & %Hctx & Hs & Hw & Ht)".
    iMod (attach_after_wait with "Hs Hw Ht Hwait") as (after Hattach) "[Hs Hrun]"; first done.
    iExists after. iApply (record_entry with "Hc Hs Hrun"); [done|done|].
    apply entered_valid. split; first done. intros u [= ->]. done.
  Qed.

  Lemma enter_current γ κ w ctx t s :
    outside_finalization status -> association ctx = CurrentAssociation t ->
    scoped_scheduler γ κ w ctx s ==∗
    ⌜ensure_step scheduler_gil w ctx s t s⌝ ∗ scope_ticket κ w ctx ∗
      scoped_scheduler γ κ w (entered_scope ctx t) s.
  Proof.
    iIntros (Hstatus Hcurrent) "H".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iDestruct "H" as "(Hc & %Hctx & Hs & Hrun)". rewrite Hcurrent.
    iApply (record_entry with "Hc Hs Hrun"); first done.
    - by rewrite /automatic_entry Hcurrent.
    - apply entered_valid. split; first done. rewrite /associated_thread Hcurrent. intros u [= ->]. done.
  Qed.

  Lemma record_release γ κ w ctx t s after :
    auto_valid scheduler_gil w (entered_scope ctx t) s ->
    automatic_exit scheduler_gil w ctx t s after ->
    scope_control κ w (entered_scope ctx t) -∗ scope_ticket κ w ctx -∗
    scheduler_store domain γ after -∗ mode_ticket γ w (association ctx) ==∗
    ⌜release_step scheduler_gil w ctx t s after⌝ ∗ scoped_scheduler γ κ w ctx after.
  Proof.
    iIntros (Hbefore Hstep) "Hc Hticket Hs Hmode".
    have Hconsistent := proj1 (proj1 (entered_valid _ _) (proj1 (proj2 Hbefore))).
    iMod (leave_control with "Hc Hticket") as "Hc".
    iAssert (scoped_scheduler γ κ w ctx after) with "[Hc Hs Hmode]" as "H"; first by iFrame.
    iDestruct (schedule_valid with "H") as %Hafter; first exact (proj1 (proj1 Hbefore)).
    iModIntro. by iFrame.
  Qed.

  Lemma release_current γ κ w ctx t s :
    outside_finalization status -> association ctx = CurrentAssociation t ->
    scoped_scheduler γ κ w (entered_scope ctx t) s -∗ scope_ticket κ w ctx ==∗
    ⌜release_step scheduler_gil w ctx t s s⌝ ∗ scoped_scheduler γ κ w ctx s.
  Proof.
    iIntros (Hstatus Hcurrent) "H Hticket".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iDestruct "H" as "(Hc & _ & Hs & Hrun)".
    iApply (record_release with "Hc Hticket Hs [Hrun]"); first done.
    - by rewrite /automatic_exit Hcurrent.
    - by rewrite Hcurrent.
  Qed.

  Lemma release_saved γ κ w t older s :
    let prior := AutoContext (SavedAssociation t) older in
    let after := detach_state domain s w main in
    outside_finalization status ->
    scoped_scheduler γ κ w (entered_scope prior t) s -∗ scope_ticket κ w prior ==∗
    ⌜release_step scheduler_gil w prior t s after⌝ ∗ scoped_scheduler γ κ w prior after ∗
      domain_ticket γ (domain main) (None : option T).
  Proof.
    iIntros (prior after Hstatus) "H Hticket".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iDestruct "H" as "(Hc & _ & Hs & Hrun)".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & %Hdetach)".
    iFrame "Hd". iApply (record_release with "Hc Hticket Hs [Hw Ht]"); [done|done|by iFrame].
  Qed.

  (* Clearing can change the schedule. The callback receives the still
     attached state and its complete scope stack. The retiring ticket
     remains outside the callback, which must restore that same stack. *)
  Definition cleanup_hook γ κ w t s : iProp Σ :=
    (scoped_scheduler γ κ w (entered_scope initial t) s ==∗
      ∃ cleared, ⌜clear w t s cleared⌝ ∗ scoped_scheduler γ κ w (entered_scope initial t) cleared)%I.

  Lemma release_automatic γ κ w t s :
    outside_finalization status ->
    scoped_scheduler γ κ w (entered_scope initial t) s -∗ scope_ticket κ w initial -∗
    cleanup_hook γ κ w t s ==∗
    ∃ after, ⌜release_step scheduler_gil w initial t s after⌝ ∗
      scoped_scheduler γ κ w initial after ∗ domain_ticket γ (domain main) (None : option T) ∗
      retired_registration (Native:=Native) (I:=I) γ t.
  Proof.
    iIntros (Hstatus) "H Hticket Hclear".
    iDestruct (schedule_valid with "H") as %Hbefore; first done.
    iMod ("Hclear" with "H") as (cleared Hclear) "H".
    iDestruct (schedule_valid with "H") as %Hcleared; first done.
    iDestruct "H" as "(Hc & _ & Hs & Hrun)".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & %Hdetach)".
    iDestruct (saved_state_unattached with "Hs Ht Hw") as %Hfree.
    iMod (retire_registration _ _ _ _ _ _ Hfree with "Hs Ht") as "[Hs Hgone]".
    iExists (retire_thread (detach_state domain cleared w main) t). iFrame "Hd Hgone".
    iApply (record_release with "Hc Hticket Hs Hw"); first done.
    by exists cleared, (detach_state domain cleared w main).
  Qed.

  Lemma reenter_during_cleanup γ κ w t s :
    outside_finalization status -> clear w t s s -> ⊢ cleanup_hook γ κ w t s.
  Proof.
    iIntros (Hstatus Hclear) "H".
    iMod (enter_current γ κ w (entered_scope initial t) t s Hstatus eq_refl with "H") as "(_ & Hinner & H)".
    iMod (release_current γ κ w (entered_scope initial t) t s Hstatus eq_refl with "H Hinner") as "[_ H]".
    iModIntro. iExists s. by iFrame.
  Qed.

  (* Save and restore while any number of Ensure calls remain open.
     None of the pending scope tickets are consumed or reissued. *)
  Lemma save_scoped γ κ w t older s :
    let after := detach_state domain s w main in
    scoped_scheduler γ κ w (AutoContext (CurrentAssociation t) older) s ==∗
    ⌜release_thread domain w t main s after⌝ ∗
      scoped_scheduler γ κ w (AutoContext (SavedAssociation t) older) after ∗
      domain_ticket γ (domain main) (None : option T).
  Proof.
    iIntros (after) "(Hc & %Hctx & Hs & Hrun)".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & %Hdetach)".
    iMod (edit_association _ _ _ (SavedAssociation t) with "Hc") as "Hc".
    iModIntro. by iFrame.
  Qed.

  Lemma restore_scoped γ κ w t older s :
    outside_finalization status ->
    scoped_scheduler γ κ w (AutoContext (SavedAssociation t) older) s -∗
    after_wait γ w t s ==∗
    ∃ after, ⌜wait_and_attach scheduler_gil w t s after⌝ ∗
      scoped_scheduler γ κ w (AutoContext (CurrentAssociation t) older) after.
  Proof.
    iIntros (Hstatus) "(Hc & %Hctx & Hs & Hw & Ht) Hwait".
    iMod (attach_after_wait with "Hs Hw Ht Hwait") as (after Hattach) "[Hs Hrun]"; first done.
    iMod (edit_association _ _ _ (CurrentAssociation t) with "Hc") as "Hc".
    iModIntro. iExists after. by iFrame.
  Qed.

  Context `{!ghost_varG Σ execution_stage}.

  (* A complete round trip with a finalizer reentering this worker.
     In this example clearing leaves the scheduler unchanged. The wait
     can still observe arbitrary interference from other workers. *)
  Theorem guarded_automatic γ κ w t s process interpreter q :
    thread_homes s !! t = None ->
    (forall during, ensure_step scheduler_gil w initial s t during -> clear w t during during) ->
    status_control process interpreter status -∗ running_guard process interpreter q -∗
    scoped_scheduler γ κ w initial s -∗ after_wait γ w t (bind_thread s t w main) ==∗
    ∃ after, ⌜balanced_scope scheduler_gil w initial s after ∧
      current_thread after w = Some None ∧ state_interpreter after t = None⌝ ∗
      status_control process interpreter status ∗ running_guard process interpreter q ∗
      scoped_scheduler γ κ w initial after ∗ domain_ticket γ (domain main) (None : option T) ∗
      retired_registration (Native:=Native) (I:=I) γ t.
  Proof.
    iIntros (Hfresh Hclear) "Hstatus Hguard H Hwait".
    iDestruct (guarded_status with "Hstatus Hguard") as %Hrunning.
    iMod (enter_automatic _ _ _ _ _ Hrunning Hfresh with "H Hwait") as (during Hfirst) "[Ht H]".
    iPoseProof (reenter_during_cleanup γ κ w t during Hrunning (Hclear _ Hfirst)) as "Hclear".
    iMod (release_automatic _ _ _ _ _ Hrunning with "H Ht Hclear")
      as (after Hlast) "(H & Hd & Hgone)".
    iDestruct "H" as "(Hc & Hvalid & Hs & Hw)".
    iDestruct (retired_no_interpreter with "Hs Hgone") as %Hnone.
    iDestruct (detached_query with "Hs Hw") as %Hdetached.
    iModIntro. iExists after. iFrame. iPureIntro. split; last done. by exists t, during.
  Qed.
End Registration.

Example fresh_scope_reentry `{!ghost_mapG Σ nat (worker_slot nat),
    !ghost_mapG Σ nat (option (thread_home nat nat)), !ghost_mapG Σ nat (option nat),
    !ghost_mapG Σ nat (handler_stack (worker_id nat * gil_mode nat)), !ghost_varG Σ execution_stage} :
  let worker := Worker 6 0 in
  let initial := AutoContext (@NoAssociation nat) [] in
  let quiet := (λ (_ : worker_id nat) (_ : nat), @eq (schedule nat nat nat nat)) in
  let model := scheduler_gil id 2 (RunStatus Serving Serving) quiet quiet in
  ⊢ |==> ∃ γ κ before after,
    ⌜balanced_scope model worker initial before after ∧ current_thread after worker = Some None ∧
      state_interpreter after 8 = None⌝ ∗
    scoped_scheduler id 2 γ κ worker initial after ∗ domain_ticket γ 2 (None : option nat) ∗
    retired_registration (Native:=nat) (I:=nat) γ 8.
Proof.
  intros worker initial quiet model.
  iMod (new_schedule (Native:=nat) (T:=nat) (id : nat -> nat)) as (γ) "Hs".
  iMod (new_worker _ _ _ 6 with "Hs") as "[Hs Hw]"; first done.
  iMod (new_domain _ _ _ 2 with "Hs") as "[Hs Hd]"; first done.
  iMod (new_scopes worker (@NoAssociation nat)) as (κ) "Hc".
  iMod new_status as (p i) "[Hstatus Hguard]".
  set before := add_domain (add_worker (Schedule ∅ ∅ ∅ : schedule nat nat nat nat) 6) 2.
  iMod (guarded_automatic id 2 (RunStatus Serving Serving) quiet quiet γ κ worker 8 before
    with "Hstatus Hguard [Hs Hw Hc] [Hd]") as (after Hbalanced) "(_ & _ & H & Hd & Hgone)".
  - done.
  - intros. done.
  - by iFrame.
  - iIntros "Hs". iModIntro. iExists _. by iFrame.
  - iModIntro. iExists γ, κ, before, after. by iFrame.
Qed.
