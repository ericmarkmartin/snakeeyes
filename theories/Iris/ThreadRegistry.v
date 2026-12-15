From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch.
From SnakeEyes.Iris Require Import Threads.

Section Registry.
  Context {I : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T)}.
  Variable domain : I -> D.
  Implicit Types (γ : schedule_names) (s : schedule Native T I D)
    (w worker : worker_id Native) (t : T) (i : I) (d : D) (n : Native).

  Lemma new_worker γ s n :
    native_workers s !! n = None -> scheduler_store domain γ s ==∗
    scheduler_store domain γ (add_worker s n) ∗
      worker_ticket γ (Worker n 0) (@WorkerDetached T).
  Proof.
    iIntros (Hfresh) "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_insert n (WorkerSlot 0 (@WorkerDetached T)) with "Hworkers")
      as "[Hworkers Hw]"; first done.
    iModIntro. rewrite /scheduler_store -assoc. iSplit.
    - iPureIntro. apply add_worker_coherent; [done|by left].
    - rewrite /add_worker /start_worker /set_worker /next_worker Hfresh /=. by iFrame.
  Qed.

  Lemma stop_worker γ s w :
    scheduler_store domain γ s -∗ worker_ticket γ w (@WorkerDetached T) ==∗
    scheduler_store domain γ (exit_worker s w) ∗ worker_ticket γ w (@WorkerExited T) ∗
      ⌜obsolete (native_workers (exit_worker s w)) w⌝.
  Proof.
    iIntros "Hs Hw". iDestruct (worker_lookup with "Hs Hw") as %Hd.
    iDestruct "Hs" as "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_update (WorkerSlot (generation w) (@WorkerExited T)) with "Hworkers Hw")
      as "[Hworkers Hw]". iModIntro. iFrame. iPureIntro. split.
    - by apply exit_worker_coherent.
    - by apply exited_obsolete.
  Qed.

  Lemma reuse_worker γ s w :
    let next := Worker (native_id w) (S (generation w)) in
    let after := add_worker s (native_id w) in
    scheduler_store domain γ s -∗ worker_ticket γ w (@WorkerExited T) ==∗
    scheduler_store domain γ after ∗ worker_ticket γ next (@WorkerDetached T) ∗
      ⌜current_thread after w = None ∧ current_thread after next = Some None⌝.
  Proof.
    iIntros (next after) "Hs Hw". iDestruct (worker_lookup with "Hs Hw") as %Hexit.
    iDestruct "Hs" as "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_update (WorkerSlot (S (generation w)) (@WorkerDetached T))
      with "Hworkers Hw") as "[Hworkers Hw]".
    have Hnext : next_worker (native_workers s) (native_id w) = next
      by exact (proj1 (reused_worker _ _ Hexit)).
    iModIntro. rewrite /scheduler_store -assoc. iSplit.
    - iPureIntro. apply add_worker_coherent; first done. right. by exists (generation w).
    - rewrite /after /add_worker /= /start_worker Hnext. iFrame.
      iPureIntro. split.
      + apply obsolete_no_query.
        exists (generation next), WorkerDetached. rewrite /set_worker /= lookup_insert_eq.
        split; first done. left. lia.
      + apply current_detached.
        apply set_worker_here.
  Qed.

  Lemma new_domain γ s d :
    domain_owners s !! d = None -> scheduler_store domain γ s ==∗
    scheduler_store domain γ (add_domain s d) ∗ domain_ticket γ d (None : option T).
  Proof.
    iIntros (Hfresh) "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_insert d (None : option T) with "Hdomains") as "[Hdomains Hd]"; first done.
    iModIntro. iFrame. iPureIntro. by apply add_domain_coherent.
  Qed.

  Lemma register_state γ s status t w i mode :
    outside_finalization status -> thread_homes s !! t = None -> mode ≠ WorkerExited ->
    scheduler_store domain γ s -∗ worker_ticket γ w (mode : worker_mode T) ==∗
    scheduler_store domain γ (bind_thread s t w i) ∗ worker_ticket γ w mode ∗
    state_ticket γ t w i ∗ ⌜registered (bind_thread s t w i) t w i⌝.
  Proof.
    iIntros (_ Hfresh _) "(%Hvalid & Hworkers & Hstates & Hdomains) $".
    iMod (ghost_map_insert t (Some (ThreadHome w i)) with "Hstates") as "[Hstates Ht]"; first done.
    iModIntro. iFrame. iPureIntro. split; last by apply bound_here.
    apply record_thread_coherent; first done. by apply fresh_thread_unattached with domain.
  Qed.

  Lemma saved_state_unattached γ s w t i :
    scheduler_store domain γ s -∗ state_ticket γ t w i -∗
    worker_ticket γ w (@WorkerDetached T) -∗ ⌜unattached s t⌝.
  Proof.
    iIntros "Hs Ht Hw". iDestruct (worker_lookup with "Hs Hw") as %Hd.
    iDestruct (state_lookup with "Hs Ht") as %Hreg.
    iDestruct "Hs" as "[%Hvalid _]". iPureIntro. by eapply registered_detached.
  Qed.

  (* The old registration can remain after a native worker exits.
     It cannot authorize any new attachment without an explicit move. *)
  Lemma obsolete_registration γ s t w i :
    obsolete (native_workers s) w ->
    scheduler_store domain γ s -∗ state_ticket γ t w i -∗
    ⌜unattached s t ∧ ∀ status worker j, ~can_attach domain status s worker t j⌝.
  Proof.
    iIntros (Hstale) "Hs Ht". iDestruct (state_lookup with "Hs Ht") as %Ht.
    iDestruct "Hs" as "[%Hcoherent _]". iPureIntro. split.
    - intros worker Hcurrent.
      destruct (proj1 Hcoherent _ _ Hcurrent) as (j & _ & Hhome & _).
      destruct (registered_unique _ _ _ _ _ _ Ht Hhome) as [<- _].
      apply (stale_worker_inactive _ _ Hstale). exists (WorkerAttached t). split; [done|discriminate].
    - intros status worker j Hattach.
      destruct (registered_unique _ _ _ _ _ _ Ht (proj1 (proj2 (proj2 Hattach)))) as [<- <-].
      exact (stale_cannot_attach _ _ _ _ _ _ Hstale Hattach).
  Qed.

  Definition retired_registration γ t : iProp Σ :=
    (t ↪[state_map γ]□ (None : option (thread_home Native I)))%I.

  (* This only retires a logical registration. An implementation must
     separately account for clearing a thread's fields and callbacks. *)
  Lemma retire_registration γ s w t i :
    unattached s t -> scheduler_store domain γ s -∗ state_ticket γ t w i ==∗
    scheduler_store domain γ (retire_thread s t) ∗ retired_registration γ t.
  Proof.
    iIntros (Hfree) "(%Hvalid & Hworkers & Hstates & Hdomains) Ht".
    iMod (ghost_map_update (None : option (thread_home Native I)) with "Hstates Ht")
      as "[Hstates Ht]". iMod (ghost_map_elem_persist with "Ht") as "Ht".
    iModIntro. iFrame. iPureIntro. by apply record_thread_coherent.
  Qed.

  Lemma retired_no_interpreter γ s t :
    scheduler_store domain γ s -∗ retired_registration γ t -∗ ⌜state_interpreter s t = None⌝.
  Proof.
    iIntros "(_ & _ & Hstates & _) Ht".
    iDestruct (ghost_map_lookup with "Hstates Ht") as %Hgone.
    iPureIntro. by rewrite /state_interpreter Hgone.
  Qed.

  Variable allowed : T -> worker_id Native -> worker_id Native -> I -> Prop.
  Variable permit : T -> worker_id Native -> worker_id Native -> I -> iProp Σ.

  (* A movable-state binding supplies and consumes a separate permission.
     Ordinary save and restore never change a registration's owner. *)
  Lemma move_registration γ s status t w worker i mode :
    outside_finalization status -> unattached s t -> mode ≠ WorkerExited ->
    (permit t w worker i -∗ ⌜allowed t w worker i⌝) -∗ permit t w worker i -∗
    scheduler_store domain γ s -∗ state_ticket γ t w i -∗
    worker_ticket γ worker (mode : worker_mode T) ==∗
    scheduler_store domain γ (bind_thread s t worker i) ∗ state_ticket γ t worker i ∗
    worker_ticket γ worker mode ∗
    ⌜rebind_thread allowed status t w worker i s (bind_thread s t worker i)⌝.
  Proof.
    iIntros (Hstatus Hfree Hactive) "Hallows Hpermit Hs Ht Hw".
    iDestruct ("Hallows" with "Hpermit") as %Hallowed.
    iDestruct (worker_lookup with "Hs Hw") as %Hw. iDestruct (state_lookup with "Hs Ht") as %Ht.
    iDestruct "Hs" as "(%Hvalid & Hworkers & Hstates & Hdomains)".
    iMod (ghost_map_update (Some (ThreadHome worker i)) with "Hstates Ht") as "[Hstates Ht]".
    iModIntro. iFrame. iPureIntro. split; first by apply record_thread_coherent.
    split; first done. split; first done. split; first done. split; [by exists mode|done].
  Qed.
End Registry.

Example saved_state_after_reuse `{!ghost_mapG Σ nat (worker_slot nat),
    !ghost_mapG Σ nat (option (thread_home nat nat)), !ghost_mapG Σ nat (option nat)} :
  ⊢ |==> ∃ γ s, scheduler_store (id : nat -> nat) γ s ∗
    worker_ticket γ (Worker 4 1) (@WorkerDetached nat) ∗ state_ticket γ 9 (Worker 4 0) 2 ∗
    ⌜current_thread s (Worker 4 0) = None ∧ current_thread s (Worker 4 1) = Some None ∧
      unattached s 9 ∧ ∀ status worker j, ~can_attach id status s worker 9 j⌝.
Proof.
  iMod (new_schedule (Native:=nat) (T:=nat) (id : nat -> nat)) as (γ) "Hs".
  iMod (new_worker _ _ _ 4 with "Hs") as "[Hs Hw]"; first done.
  iMod (register_state _ _ _ (RunStatus Serving Serving) 9 _ 2 _ with "Hs Hw")
    as "(Hs & Hw & Ht & _)"; [done|done|discriminate|].
  iMod (stop_worker with "Hs Hw") as "(Hs & Hold & %Hstale)".
  iMod (reuse_worker with "Hs Hold") as "(Hs & Hw & %Hqueries)".
  destruct Hqueries as [Hg Hnext].
  iDestruct (obsolete_registration with "Hs Ht") as %Hblocked.
  { apply start_advances. done. }
  iModIntro. iExists γ, _. by iFrame.
Qed.
