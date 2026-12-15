From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch StateLifecycle
  ThreadBootstrap ThreadShutdown.
From SnakeEyes.Iris Require Import ThreadIdentity Threads ThreadRegistry StateRegistry
  ThreadBootstrap SubinterpreterStorage.

Section Shutdown.
  Context {I : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase}.
  Variable domain : I -> D.
  Variable initialized disposable : I -> iProp Σ.
  Implicit Types (γ : schedule_names) (κ : gname) (s : schedule Native T I D)
    (m : gmap I interpreter_phase) (w : worker_id Native) (t u : T) (i j : I) (Q : iProp Σ).

  (* Final removal after the interpreter's callbacks have run and the
     last registration has been established. Other interpreters can
     survive this step when retiring a subinterpreter. *)
  Lemma retire_attached γ κ s m w t i Q :
    last_registration s t i ->
    scheduler_store domain γ s -∗ running_ticket domain γ w t i -∗
    interpreter_registry κ m -∗ interpreter_claim initialized disposable κ i ReadyInterpreter -∗
    (initialized i ==∗ disposable i) -∗ (disposable i ==∗ Q) ==∗
    scheduler_store domain γ (retire_current domain s w t i) ∗
    worker_ticket γ w (@WorkerDetached T) ∗ domain_ticket γ (domain i) (None : option T) ∗
    interpreter_registry κ (<[i := RetiredInterpreter]> m) ∗
    retired_registration (Native:=Native) (I:=I) γ t ∗
    interpreter_claim initialized disposable κ i RetiredInterpreter ∗
    ⌜no_registrations (retire_current domain s w t i) i⌝ ∗ Q.
  Proof.
    iIntros (Hlast) "Hs Hrun Hm Hi Hclear Hdispose".
    iMod (registry_clear with "Hm Hi Hclear") as "[Hm Hcleared]".
    iMod (detach_worker with "Hs Hrun") as "(Hs & Hw & Ht & Hd & _)".
    iDestruct (saved_state_unattached with "Hs Ht Hw") as %Hfree.
    iMod (retire_registration _ _ _ _ _ _ Hfree with "Hs Ht") as "[Hs Hgone]".
    iMod (registry_delete with "Hm Hcleared Hdispose") as "(Hm & Hretired & HQ)".
    rewrite insert_insert_eq. iModIntro. iFrame. iPureIntro. by apply last_state_removed.
  Qed.

  Definition main_retired γ κ s m w t i : iProp Σ :=
    (scheduler_store domain γ (retire_current domain s w t i) ∗
      worker_ticket γ w (@WorkerDetached T) ∗ domain_ticket γ (domain i) (None : option T) ∗
      interpreter_registry κ (<[i := RetiredInterpreter]> m) ∗
      retired_registration (Native:=Native) (I:=I) γ t ∗
      interpreter_claim initialized disposable κ i RetiredInterpreter ∗
      ⌜retired_runtime (retire_current domain s w t i) (<[i := RetiredInterpreter]> m)⌝)%I.

  Lemma shutdown_main γ κ s m w t i Q :
    quiescent s m t i ->
    scheduler_store domain γ s -∗ running_ticket domain γ w t i -∗
    interpreter_registry κ m -∗ interpreter_claim initialized disposable κ i ReadyInterpreter -∗
    (initialized i ==∗ disposable i) -∗ (disposable i ==∗ Q) ==∗
    main_retired γ κ s m w t i ∗ Q.
  Proof.
    iIntros (Hquiet) "Hs Hrun Hm Hi Hclear Hdispose".
    have Hlast : last_registration s t i by intros u Hu; exact (proj1 (proj1 Hquiet u i Hu)).
    iMod (retire_attached γ κ s m w t i Q Hlast with "Hs Hrun Hm Hi Hclear Hdispose")
      as "(Hs & Hw & Hd & Hm & Ht & Hi & _ & HQ)".
    iDestruct "Hs" as "[%Hcoherent Hs]". iModIntro.
    rewrite /main_retired /scheduler_store. iFrame. iPureIntro.
    split; first done. by apply retired_after_shutdown.
  Qed.

  Lemma bootstrap_shutdown w t i Q :
    initialized i -∗ (initialized i ==∗ disposable i) -∗ (disposable i ==∗ Q) ==∗
    ∃ γ κ, main_retired γ κ (initial_schedule domain w t i) {[i := ReadyInterpreter]} w t i ∗ Q.
  Proof.
    iIntros "Hi Hclear Hdispose".
    iMod (bootstrap_main domain initialized disposable w t i with "Hi")
      as (γ κ) "(Hs & Hrun & Hm & Hi)".
    iMod (shutdown_main _ _ _ _ _ _ _ _ (initial_quiescent domain w t i)
      with "Hs Hrun Hm Hi Hclear Hdispose") as "H".
    iModIntro. by iExists γ, κ.
  Qed.

  Context `{!ghost_varG Σ execution_stage}.
  Implicit Types (process interpreter : gname).

  Definition finalized process interpreter : iProp Σ :=
    (ghost_var process 1 Finalized ∗ ghost_var interpreter 1 Finalized)%I.

  Lemma finalized_excludes_guard process interpreter q :
    finalized process interpreter -∗ running_guard process interpreter q -∗ False.
  Proof.
    iIntros "[Hdone _] [Hguard _]".
    iDestruct (ghost_var_agree with "Hdone Hguard") as %Hbad. discriminate.
  Qed.

  (* The process and interpreter guards must both be recovered before
     the runtime can stop admitting execution and retire the last state. *)
  Lemma guarded_shutdown_main process interpreter γ κ s m w t i Q :
    quiescent s m t i ->
    status_control process interpreter (RunStatus Serving Serving) -∗
    running_guard process interpreter (1/2) -∗
    scheduler_store domain γ s -∗ running_ticket domain γ w t i -∗
    interpreter_registry κ m -∗ interpreter_claim initialized disposable κ i ReadyInterpreter -∗
    (initialized i ==∗ disposable i) -∗ (disposable i ==∗ Q) ==∗
    finalized process interpreter ∗ main_retired γ κ s m w t i ∗ Q.
  Proof.
    iIntros (Hquiet) "[Hp Hk] [HguardP HguardK] Hs Hrun Hm Hi Hclear Hdispose".
    iMod (begin_finalization with "Hp HguardP") as "Hp".
    iMod (begin_finalization with "Hk HguardK") as "Hk".
    iMod (shutdown_main _ _ _ _ _ _ _ _ Hquiet with "Hs Hrun Hm Hi Hclear Hdispose")
      as "[Hretired HQ]".
    iMod (finish_finalization with "Hk") as "Hk".
    iMod (finish_finalization with "Hp") as "Hp". iModIntro. by iFrame.
  Qed.
End Shutdown.
