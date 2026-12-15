From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch StateLifecycle
  ThreadBootstrap.
From SnakeEyes.Iris Require Import Threads ThreadRegistry StateRegistry ThreadBootstrap.

Section Resources.
  Context {I : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase}.
  Variable domain : I -> D.
  Variable initialized disposable : I -> iProp Σ.
  Implicit Types (γ : schedule_names) (κ : gname) (s : schedule Native T I D)
    (m : gmap I interpreter_phase) (w : worker_id Native) (t u : T) (i j : I).

  Definition child_right κ j := interpreter_claim initialized disposable κ j ReadyInterpreter.
  Definition child_gone γ κ u j : iProp Σ :=
    (retired_registration (Native:=Native) (I:=I) γ u ∗
      interpreter_claim initialized disposable κ j RetiredInterpreter)%I.

  Definition no_registrations s j := forall t, state_interpreter s t <> Some j.
  Definition last_registration s u j := forall t, state_interpreter s t = Some j -> t = u.

  Definition switch_to_child s w i u j :=
    attach_state domain (bind_thread (detach_state domain s w i) u w j) w u j.

  Lemma single_new_state s w i u j :
    no_registrations s j -> last_registration (switch_to_child s w i u j) u j.
  Proof.
    intros Hnone t Ht. destruct (decide (t = u)) as [->|Hne]; first done.
    rewrite /state_interpreter /switch_to_child /= lookup_insert_ne in Ht; last done.
    exfalso. exact (Hnone t Ht).
  Qed.

  Lemma last_state_removed s w u j :
    last_registration s u j -> no_registrations (retire_thread (detach_state domain s w j) u) j.
  Proof.
    intros Hlast t Ht. rewrite /state_interpreter /= in Ht.
    destruct (decide (t = u)) as [->|Hne].
    - by rewrite lookup_insert_eq in Ht.
    - rewrite lookup_insert_ne in Ht; last done. exact (Hne (Hlast t Ht)).
  Qed.

  (* Commit successful initialization under the shared-lock profile.
     The caller supplies the initialized fields. More general creation
     may also involve intervening schedule changes and extra workers. *)
  Lemma enter_subinterpreter γ κ s m w t i u j status :
    outside_finalization status -> domain i = domain j ->
    thread_homes s !! u = None -> m !! j = None -> no_registrations s j ->
    scheduler_store domain γ s -∗ running_ticket domain γ w t i -∗
    interpreter_registry κ m -∗ initialized j ==∗
    scheduler_store domain γ (switch_to_child s w i u j) ∗
    running_ticket domain γ w u j ∗ state_ticket γ t w i ∗
    interpreter_registry κ (<[j := ReadyInterpreter]> m) ∗ child_right κ j ∗
    ⌜last_registration (switch_to_child s w i u j) u j⌝.
  Proof.
    iIntros (Hstatus Hdomain Hfresh Hnew Hnone) "Hs Hrun Hm Hinit".
    iMod (registry_create initialized disposable κ m j Hnew with "Hm") as "[Hm Hraw]".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & _)".
    iMod (register_state _ _ _ status u w j WorkerDetached with "Hs Hw")
      as "(Hs & Hw & Hu & _)"; [done|done|discriminate|].
    iEval (rewrite Hdomain) in "Hd".
    iMod (attach_worker _ _ _ status w u j Hstatus with "Hs Hw Hu Hd") as "(Hs & Hrun & _)".
    iMod (registry_initialize with "Hm Hraw Hinit") as "[Hm Hready]".
    rewrite insert_insert_eq. iModIntro. iFrame. iPureIntro. by apply single_new_state.
  Qed.

  (* Shutdown callbacks receive the scheduler, child state, registry
     and fields. They can remove other registrations before returning
     the last state. The child's phase fragment remains with us. *)
  Lemma leave_subinterpreter γ κ s m w u j (Q : iProp Σ) :
    scheduler_store domain γ s -∗ running_ticket domain γ w u j -∗
    interpreter_registry κ m -∗ child_right κ j -∗
    (scheduler_store domain γ s -∗ running_ticket domain γ w u j -∗
      interpreter_registry κ m -∗ initialized j ==∗ ∃ checked table,
        scheduler_store domain γ checked ∗ running_ticket domain γ w u j ∗
        interpreter_registry κ table ∗ disposable j ∗ ⌜last_registration checked u j⌝) -∗
    (disposable j ==∗ Q) ==∗ ∃ after table,
      scheduler_store domain γ after ∗ worker_ticket γ w (@WorkerDetached T) ∗
      domain_ticket γ (domain j) (None : option T) ∗
      interpreter_registry κ table ∗ child_gone γ κ u j ∗
      ⌜no_registrations after j⌝ ∗ Q.
  Proof.
    iIntros "Hs Hrun Hm [Hphase Hfields] Hshutdown Hdispose".
    iMod ("Hshutdown" with "Hs Hrun Hm Hfields")
      as (checked table) "(Hs & Hrun & Hm & Hdone & %Hlast)".
    iMod (registry_clear disposable disposable κ table j with "Hm [Hphase Hdone] []")
      as "[Hm Hcleared]"; [by iFrame|by iIntros "$"|].
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Hu & Hd & _)".
    iDestruct (saved_state_unattached with "Hs Hu Hw") as %Hinactive.
    iMod (retire_registration _ _ _ _ _ _ Hinactive with "Hs Hu") as "[Hs Hgone]".
    iMod (registry_delete initialized disposable κ _ j Q with "Hm Hcleared Hdispose")
      as "(Hm & Hretired & HQ)".
    iModIntro. iExists _, _. iFrame. iPureIntro. by apply last_state_removed.
  Qed.

  Lemma retired_pair γ κ s m u j :
    scheduler_store domain γ s -∗ interpreter_registry κ m -∗ child_gone γ κ u j -∗
    ⌜state_interpreter s u = None /\ m !! j = Some RetiredInterpreter⌝.
  Proof.
    iIntros "Hs Hm [Hu Hj]".
    iDestruct (retired_no_interpreter with "Hs Hu") as %Hgone.
    iDestruct (registry_phase initialized disposable κ m j RetiredInterpreter with "Hm Hj")
      as %Hretired. done.
  Qed.
  Lemma child_right_exclusive κ j :
    child_right κ j -∗ child_right κ j -∗ False.
  Proof.
    iIntros "[H1 _] [H2 _]".
    iDestruct (ghost_map_elem_ne with "H1 H2") as %Hne. done.
  Qed.

  (* A complete example with one worker, one parent and no intervening
     schedule change. Both logical IDs survive as retired entries.
     The parent ticket is framed throughout child teardown. *)
  Theorem visit_from_main w t i u j parent_status child_status (Q : iProp Σ) :
    outside_finalization parent_status -> outside_finalization child_status ->
    domain i = domain j -> t <> u -> i <> j ->
    initialized i -∗ initialized j -∗ (initialized j ==∗ disposable j) -∗
    (disposable j ==∗ Q) ==∗ ∃ γ κ s m,
      scheduler_store domain γ s ∗ running_ticket domain γ w t i ∗
      interpreter_registry κ m ∗ interpreter_claim initialized disposable κ i ReadyInterpreter ∗
      child_gone γ κ u j ∗ Q ∗
      ⌜current_thread s w = Some (Some t) /\ state_interpreter s t = Some i /\
        state_interpreter s u = None /\ m !! j = Some RetiredInterpreter⌝.
  Proof.
    iIntros (Hparent Hchild Hdomain Htu Hij) "Hi Hj Hclear Hdispose".
    iMod (bootstrap_main domain initialized disposable w t i with "Hi")
      as (γ κ) "(Hs & Hrun & Hm & Hi)".
    have Hfresh : thread_homes (initial_schedule domain w t i) !! u = None.
    { rewrite /= lookup_singleton_None. congruence. }
    have Hnew : ({[i := ReadyInterpreter]} : gmap I interpreter_phase) !! j = None.
    { rewrite lookup_singleton_None. congruence. }
    have Hnone : no_registrations (initial_schedule domain w t i) j.
    { intros v. rewrite /state_interpreter /=.
      destruct (decide (v = t)) as [->|Hne].
      - rewrite lookup_singleton_eq /=. congruence.
      - rewrite lookup_singleton_ne; congruence. }
    iMod (enter_subinterpreter γ κ _ _ w t i u j child_status Hchild Hdomain Hfresh Hnew Hnone
      with "Hs Hrun Hm Hj") as "(Hs & Hrun & Ht & Hm & Hj & %Hlast)".
    iMod (leave_subinterpreter γ κ _ _ w u j Q with "Hs Hrun Hm Hj [Hclear] Hdispose")
      as (released m) "(Hs & Hw & Hd & Hm & Hgone & _ & HQ)".
    { iIntros "Hs Hrun Hm Hj". iMod ("Hclear" with "Hj") as "Hdone".
      iModIntro. iExists _, _. by iFrame. }
    iEval (rewrite -Hdomain) in "Hd".
    iMod (attach_worker _ _ _ parent_status w t i Hparent with "Hs Hw Ht Hd")
      as "(Hs & Hrun & _)".
    iDestruct (running_queries with "Hs Hrun") as %[Hcurrent Hhome].
    iDestruct (retired_pair with "Hs Hm Hgone") as %[Hretired Hdeleted].
    iModIntro. iExists γ, κ, _, m. by iFrame.
  Qed.
End Resources.
