From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch StateLifecycle
  ThreadBootstrap ThreadShutdown.
From SnakeEyes.Iris Require Import ThreadIdentity Threads ThreadRegistry StateRegistry
  ThreadBootstrap SubinterpreterStorage ThreadShutdown.

Section Run.
  Context {I : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase}.
  Variable domain : I -> D.
  Variable initialized disposable : I -> iProp Σ.
  Implicit Types (γ : schedule_names) (κ : gname) (s : schedule Native T I D)
    (m : gmap I interpreter_phase) (w : worker_id Native)
    (t u : T) (i j : I) (P Q : iProp Σ).

  Definition main_running γ κ s m w t i : iProp Σ :=
    (⌜quiescent s m t i⌝ ∗ scheduler_store domain γ s ∗ running_ticket domain γ w t i ∗
      interpreter_registry κ m ∗ interpreter_claim initialized disposable κ i ReadyInterpreter)%I.

  Lemma start_main w t i :
    initialized i ==∗ ∃ γ κ, main_running γ κ (initial_schedule domain w t i)
      {[i := ReadyInterpreter]} w t i.
  Proof.
    iIntros "Hi".
    iMod (bootstrap_main domain initialized disposable w t i with "Hi")
      as (γ κ) "(Hs & Hrun & Hm & Hi)".
    iModIntro. iExists γ, κ. iFrame. iPureIntro. apply initial_quiescent.
  Qed.

  (* No intervening scheduler change in this concrete profile. Each
     visit adds exactly one retired thread identity. *)
  Lemma restored_schedule s w t i u j :
    domain i = domain j -> running_state domain s w t i ->
    attach_state domain (retire_current domain (switch_to_child domain s w i u j) w u j)
      w t i = retire_thread s u.
  Proof.
    destruct s as [workers homes owners]. intros Hdomain (Hcurrent & _ & Hlocked).
    rewrite /retire_current /switch_to_child /retire_thread /bind_thread /record_thread
      /attach_state /detach_state /set_worker /= -Hdomain !insert_insert_eq.
    rewrite /current_state /worker_at /= in Hcurrent. rewrite /holds_lock /= in Hlocked.
    by rewrite (insert_id _ _ _ Hcurrent) (insert_id _ _ _ Hlocked).
  Qed.

  (* The postcondition is another admissible starting point for a
     visit with fresh identities. Previous retired entries remain. *)
  Lemma visit_main γ κ s m w t i u j parent_status child_status Q :
    outside_finalization parent_status -> outside_finalization child_status ->
    domain i = domain j -> thread_homes s !! u = None -> m !! j = None ->
    main_running γ κ s m w t i -∗ initialized j -∗
    (initialized j ==∗ disposable j) -∗ (disposable j ==∗ Q) ==∗
    main_running γ κ (retire_thread s u) (<[j := RetiredInterpreter]> m) w t i ∗
      child_gone initialized disposable γ κ u j ∗ Q.
  Proof.
    iIntros (Hparent Hchild Hdomain Hfresh Hnew)
      "(%Hquiet & Hs & Hrun & Hm & Hi) Hj Hclear Hdispose".
    iDestruct (registry_phase with "Hm Hi") as %Hready.
    iDestruct (running_lookup with "Hs Hrun") as %Hrunning.
    have Hnone : no_registrations s j.
    { intros v Hv. destruct (proj1 Hquiet _ _ Hv) as [_ ->]. congruence. }
    iMod (enter_subinterpreter domain initialized disposable γ κ s m w t i u j child_status
      Hchild Hdomain Hfresh Hnew Hnone with "Hs Hrun Hm Hj")
      as "(Hs & Hchild & Ht & Hm & Hj & %Hlast)".
    iMod (retire_attached domain initialized disposable γ κ _ _ w u j Q Hlast
      with "Hs Hchild Hm Hj Hclear Hdispose") as "(Hs & Hw & Hd & Hm & Hu & Hj & _ & HQ)".
    iEval (rewrite -Hdomain) in "Hd".
    iMod (attach_worker _ _ _ parent_status w t i Hparent with "Hs Hw Ht Hd")
      as "(Hs & Hrun & _)".
    iEval (rewrite (restored_schedule _ _ _ _ _ _ Hdomain Hrunning)) in "Hs".
    iEval (rewrite insert_insert_eq) in "Hm".
    iModIntro. iFrame. iPureIntro. by eapply quiescent_after_visit.
  Qed.

  Context `{!ghost_varG Σ execution_stage}.

  Theorem interpreter_cycle w t i u j P Q :
    domain i = domain j -> t <> u -> i <> j ->
    initialized i -∗ initialized j -∗
    (initialized j ==∗ disposable j) -∗ (disposable j ==∗ P) -∗
    (initialized i ==∗ disposable i) -∗ (disposable i ==∗ Q) ==∗
    ∃ process interpreter γ κ,
      finalized process interpreter ∗
      main_retired domain initialized disposable γ κ
        (retire_thread (initial_schedule domain w t i) u)
        (<[j := RetiredInterpreter]> {[i := ReadyInterpreter]}) w t i ∗
      child_gone initialized disposable γ κ u j ∗ P ∗ Q.
  Proof.
    iIntros (Hdomain Htu Hij) "Hi Hj HclearJ HdisposeJ HclearI HdisposeI".
    iMod new_status as (process interpreter) "[Hstatus Hguard]".
    iMod (start_main w t i with "Hi") as (γ κ) "Hmain".
    have Hserving : outside_finalization (RunStatus Serving Serving) by done.
    iMod (visit_main γ κ _ _ w t i u j (RunStatus Serving Serving)
      (RunStatus Serving Serving) P Hserving Hserving Hdomain with "Hmain Hj HclearJ HdisposeJ")
      as "((%Hquiet & Hs & Hrun & Hm & Hi) & Hgone & HP)";
      [rewrite /= lookup_singleton_None; congruence|rewrite lookup_singleton_None; congruence|].
    iMod (guarded_shutdown_main domain initialized disposable process interpreter γ κ _ _ w t i Q
      Hquiet with "Hstatus Hguard Hs Hrun Hm Hi HclearI HdisposeI") as "(Hdone & Hretired & HQ)".
    iModIntro. iExists process, interpreter, γ, κ. by iFrame.
  Qed.
End Run.
