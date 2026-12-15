From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Metadata ThreadIdentity Threads ThreadAPI StateLifecycle
  ThreadBootstrap ThreadShutdown Embedding.
From SnakeEyes.Iris Require Import ThreadIdentity Threads ThreadRegistry StateRegistry
  ThreadBootstrap ThreadShutdown InterpreterRun Embedding.

Section Storage.
  Context {W I O C E F : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase,
    !ghost_varG Σ execution_stage}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable fields : lifecycle W T I O C E.
  Variable m : embedding W T I F.
  Variable initialized disposable : I -> iProp Σ.
  Variable runtime : W -> option E -> iProp Σ.
  Variable preinit : iProp Σ.
  Variable config : paths -> iProp Σ.
  Variable idle : bool -> W -> iProp Σ.
  Variable reservation : bool -> paths -> W -> iProp Σ.
  Local Notation domain := (lock_domain model).
  Local Notation schedule_at := (schedule_of model).
  Local Notation ready := (active model worker fields).
  Implicit Types (t : T) (i : I) (w after : W).

  (* The scheduler and registry are per run. Restart can reuse native
     addresses without turning old claims into claims on a new run. *)
  Definition running t i w : iProp Σ :=
    (⌜ready t i w⌝ ∗ runtime w None ∗ ∃ p k γ κ registry,
      status_control p k (RunStatus Serving Serving) ∗ running_guard p k (1/2) ∗
      main_running domain initialized disposable γ κ (schedule_at w) registry worker t i)%I.

  Definition resources := ProcessOps preinit config idle reservation running.

  Lemma publish_main signals settings w t i after :
    startup m signals settings w t i after ->
    schedule_at after = initial_schedule domain worker t i ->
    phase fields after i = Some ReadyInterpreter ->
    outside_finalization (status_of model after i) -> usable_state model after t i ->
    (0 <= state_number model t)%Z -> (0 <= interpreter_number model i)%Z ->
    initialized i -∗ runtime after None ==∗ process m resources (Online t i) after.
  Proof.
    iIntros ([_ Hconsistent] Hinitial Hready Hstatus Husable Ht Hi) "Hi Hw".
    have Hactive := initial_active model worker fields t i after
      Hinitial Hready Hstatus Husable Ht Hi.
    iMod new_status as (p k) "[Hctrl Hguard]".
    iMod (start_main domain initialized disposable worker t i with "Hi") as (γ κ) "Hmain".
    iModIntro. rewrite /process /resources /= /running.
    iSplit; first done. iSplit; first done. iFrame "Hw".
    iExists p,k,γ,κ,{[i := ReadyInterpreter]}. rewrite Hinitial. by iFrame.
  Qed.

  (* A normal API call can take the runtime while retaining the guarded
     lifetime. Recover the process at the new world when the same main
     thread has been restored and the scheduler is unchanged. *)
  Lemma enter_runtime t i w :
    process m resources (Online t i) w -∗
    ⌜ready t i w⌝ ∗ runtime w None ∗
    (∀ after, ⌜ready t i after ∧ consistent m (Online t i) after ∧ schedule_at after = schedule_at w⌝ -∗
      runtime after None -∗ process m resources (Online t i) after).
  Proof.
    rewrite /process /resources /= /running.
    iIntros "(_ & %Hready & $ & Hregistration)". iSplit; first done.
    iIntros (after (Hactive & Hconsistent & Hsame)) "Hw".
    rewrite Hsame. by iFrame.
  Qed.

  Definition stopped t i w :=
    (∃ p k γ κ registry, finalized p k ∗
      main_retired domain initialized disposable γ κ (schedule_at w) registry worker t i)%I.

  (* This accounts for the ghost state after the implementation has
     established the cleanup transitions. It does not perform I/O or
     call finalizers through a ghost update. *)
  Lemma retire_main t i w failed after :
    teardown m t i w failed after ->
    process m resources (Online t i) w -∗
    (runtime w None -∗ initialized i ==∗ disposable i) -∗
    (disposable i ==∗ preinit ∗ config (path_state m after) ∗ idle true after) ==∗
    stopped t i w ∗ process m resources (Dormant true (path_state m after)) after.
  Proof.
    iIntros (Hdone) "Hprocess Hclear Hdelete".
    iDestruct "Hprocess" as "[%Hlive (_ & Hw & H)]".
    iDestruct "H" as (p k γ κ registry) "(Hctrl & Hguard & %Hquiet & Hs & Hrun & Hreg & Hi)".
    iMod (guarded_shutdown_main domain initialized disposable p k γ κ _ _ worker t i _
      Hquiet with "Hctrl Hguard Hs Hrun Hreg Hi (Hclear Hw) Hdelete") as "(Hfinal & Hgone & Hidle)".
    iModIntro. iSplitL "Hfinal Hgone".
    - iExists p,k,γ,κ,registry. by iFrame.
    - rewrite /process /resources /=. iFrame.
      iPureIntro. apply (proj1 (after_finalize m (Online t i) w failed
        (Dormant true (path_state m after)) after Hlive (conj Hdone eq_refl))).
  Qed.
End Storage.
