From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch.
From SnakeEyes.Iris Require Import ThreadIdentity.

Definition schedulerΣ (Native T I D : Type) `{Countable Native, Countable T, Countable D}
    : gFunctors :=
  #[ghost_mapΣ Native (worker_slot T); ghost_mapΣ T (option (thread_home Native I));
    ghost_mapΣ D (option T); ghost_varΣ execution_stage].

Record schedule_names := ScheduleNames {
  worker_map : gname;
  state_map : gname;
  domain_map : gname
}.

Section Scheduler.
  Context {I : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T)}.
  Variable domain : I -> D.
  Implicit Types (γ : schedule_names) (s : schedule Native T I D)
    (w worker : worker_id Native) (t u : T) (i j : I) (d : D).

  Definition scheduler_store γ s : iProp Σ :=
    (⌜coherent_schedule domain s⌝ ∗ ghost_map_auth (worker_map γ) 1 (native_workers s) ∗
      ghost_map_auth (state_map γ) 1 (thread_homes s) ∗
      ghost_map_auth (domain_map γ) 1 (domain_owners s))%I.

  Definition worker_ticket γ w (mode : worker_mode T) : iProp Σ :=
    (native_id w ↪[worker_map γ] (WorkerSlot (generation w) mode))%I.
  Definition state_ticket γ t w i : iProp Σ :=
    (t ↪[state_map γ] (Some (ThreadHome w i)))%I.
  Definition domain_ticket γ d (owner : option T) : iProp Σ :=
    (d ↪[domain_map γ] owner)%I.

  (* Only this combination authorizes a running thread. A worker
     cannot use another thread's state or another interpreter's lock. *)
  Definition running_ticket γ w t i : iProp Σ :=
    (worker_ticket γ w (WorkerAttached t) ∗ state_ticket γ t w i ∗
      domain_ticket γ (domain i) (Some t))%I.

  Lemma new_schedule :
    ⊢ |==> ∃ γ, scheduler_store γ (Schedule ∅ ∅ ∅).
  Proof.
    iMod (ghost_map_alloc_empty (K:=Native) (V:=worker_slot T)) as (a) "Ha".
    iMod (ghost_map_alloc_empty (K:=T) (V:=option (thread_home Native I))) as (b) "Hb".
    iMod (ghost_map_alloc_empty (K:=D) (V:=option T)) as (c) "Hc".
    iModIntro. iExists (ScheduleNames a b c). iFrame. iPureIntro. apply empty_schedule.
  Qed.

  Lemma worker_lookup γ s w mode :
    scheduler_store γ s -∗ worker_ticket γ w mode -∗ ⌜worker_at (native_workers s) w mode⌝.
  Proof. iIntros "(_ & Hw & _) H". iApply (ghost_map_lookup with "Hw H"). Qed.

  Lemma state_lookup γ s w t i :
    scheduler_store γ s -∗ state_ticket γ t w i -∗ ⌜registered s t w i⌝.
  Proof. iIntros "(_ & _ & Ht & _) H". iApply (ghost_map_lookup with "Ht H"). Qed.

  Lemma domain_lookup γ s d owner :
    scheduler_store γ s -∗ domain_ticket γ d owner -∗ ⌜domain_owners s !! d = Some owner⌝.
  Proof. iIntros "(_ & _ & _ & Hd) H". iApply (ghost_map_lookup with "Hd H"). Qed.

  Lemma running_lookup γ s w t i :
    scheduler_store γ s -∗ running_ticket γ w t i -∗ ⌜running_state domain s w t i⌝.
  Proof.
    iIntros "Hs (Hw & Ht & Hd)".
    iDestruct (worker_lookup with "Hs Hw") as %Hw.
    iDestruct (state_lookup with "Hs Ht") as %Ht.
    iDestruct (domain_lookup with "Hs Hd") as %Hd. done.
  Qed.

  Lemma running_queries γ s w t i :
    scheduler_store γ s -∗ running_ticket γ w t i -∗
    ⌜current_thread s w = Some (Some t) ∧ state_interpreter s t = Some i⌝.
  Proof.
    iIntros "Hs Hrun". iDestruct (running_lookup with "Hs Hrun") as %(Hw & Ht & _).
    iPureIntro. split; [by apply current_attached|apply interpreter_registered; by exists w].
  Qed.

  Lemma detached_query γ s w :
    scheduler_store γ s -∗ worker_ticket γ w WorkerDetached -∗
    ⌜current_thread s w = Some None⌝.
  Proof.
    iIntros "Hs Hw". iDestruct (worker_lookup with "Hs Hw") as %Hw.
    iPureIntro. by apply current_detached.
  Qed.

  Lemma running_separation γ w t i worker u j :
    running_ticket γ w t i -∗ running_ticket γ worker u j -∗
    ⌜native_id w ≠ native_id worker ∧ t ≠ u ∧ domain i ≠ domain j⌝.
  Proof.
    iIntros "(Hw & Ht & Hd) (Hw' & Hu & Hd')".
    iDestruct (ghost_map_elem_ne with "Hw Hw'") as %Hworkers.
    iDestruct (ghost_map_elem_ne with "Ht Hu") as %Hstates.
    iDestruct (ghost_map_elem_ne with "Hd Hd'") as %Hdomains. done.
  Qed.

  Lemma lock_exclusive γ w t i :
    running_ticket γ w t i -∗ domain_ticket γ (domain i) None -∗ False.
  Proof.
    iIntros "(_ & _ & Hd) Hfree". iDestruct (ghost_map_elem_ne with "Hd Hfree") as %Hne. done.
  Qed.

  (* The attachment step happens after the lock is available. An API
     binding can block before reaching this transition. *)
  Lemma attach_worker γ s status w t i :
    outside_finalization status ->
    scheduler_store γ s -∗ worker_ticket γ w WorkerDetached -∗
    state_ticket γ t w i -∗ domain_ticket γ (domain i) None ==∗
    scheduler_store γ (attach_state domain s w t i) ∗ running_ticket γ w t i ∗
      ⌜acquire_thread domain status w t i s (attach_state domain s w t i)⌝.
  Proof.
    iIntros (Hstatus) "Hs Hw Ht Hd".
    iDestruct (worker_lookup with "Hs Hw") as %Hw.
    iDestruct (state_lookup with "Hs Ht") as %Ht.
    iDestruct (domain_lookup with "Hs Hd") as %Hd.
    have Hcan : can_attach domain status s w t i by done.
    iDestruct "Hs" as "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_update (WorkerSlot (generation w) (WorkerAttached t)) with "Hworkers Hw")
      as "[Hworkers Hw]".
    iMod (ghost_map_update (Some t) with "Hdomains Hd") as "[Hdomains Hd]".
    iModIntro. iFrame. iPureIntro. split; [by eapply attach_coherent|done].
  Qed.

  Lemma detach_worker γ s w t i :
    scheduler_store γ s -∗ running_ticket γ w t i ==∗
    scheduler_store γ (detach_state domain s w i) ∗ worker_ticket γ w WorkerDetached ∗
      state_ticket γ t w i ∗ domain_ticket γ (domain i) None ∗
      ⌜release_thread domain w t i s (detach_state domain s w i)⌝.
  Proof.
    iIntros "Hs Hrun". iDestruct (running_lookup with "Hs Hrun") as %Hrun.
    iDestruct "Hrun" as "(Hw & Ht & Hd)".
    iDestruct "Hs" as "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_update (WorkerSlot (generation w) (@WorkerDetached T)) with "Hworkers Hw")
      as "[Hworkers Hw]".
    iMod (ghost_map_update (None : option T) with "Hdomains Hd") as "[Hdomains Hd]".
    iModIntro. iFrame. iPureIntro. split; [by eapply detach_coherent|done].
  Qed.

  Context `{!ghost_varG Σ execution_stage}.
  Variable process : gname.
  Variable interpreter : I -> gname.

  Lemma guarded_attach γ s status w t i q :
    status_control process (interpreter i) status -∗ running_guard process (interpreter i) q -∗
    scheduler_store γ s -∗ worker_ticket γ w WorkerDetached -∗
    state_ticket γ t w i -∗ domain_ticket γ (domain i) None ==∗
    status_control process (interpreter i) status ∗ running_guard process (interpreter i) q ∗
    scheduler_store γ (attach_state domain s w t i) ∗ running_ticket γ w t i ∗
      ⌜acquire_thread domain status w t i s (attach_state domain s w t i)⌝.
  Proof.
    iIntros "Hstatus Hguard Hs Hw Ht Hd".
    iDestruct (guarded_status with "Hstatus Hguard") as %Hr.
    iFrame "Hstatus Hguard". iApply (attach_worker with "Hs Hw Ht Hd"). done.
  Qed.
End Scheduler.
