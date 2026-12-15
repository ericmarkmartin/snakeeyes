From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch StateLifecycle.
From SnakeEyes.Iris Require Import Threads ThreadRegistry.

Section Interpreters.
  Context {I : Type} `{Countable I, !ghost_mapG Σ I interpreter_phase}.
  Variable initialized disposable : I -> iProp Σ.
  Implicit Types (κ : gname) (m : gmap I interpreter_phase) (i : I) (p : interpreter_phase).

  Definition interpreter_registry κ m : iProp Σ := ghost_map_auth κ 1 m.

  (* The binding provides the resources associated with initialized
     fields and with an interpreter that is ready for deletion. *)
  Definition interpreter_claim κ i p : iProp Σ :=
    match p with
    | RawInterpreter => (i ↪[κ] RawInterpreter)%I
    | ReadyInterpreter => (i ↪[κ] ReadyInterpreter ∗ initialized i)%I
    | ClearedInterpreter => (i ↪[κ] ClearedInterpreter ∗ disposable i)%I
    | RetiredInterpreter => (i ↪[κ]□ RetiredInterpreter)%I
    end.

  Lemma registry_empty : ⊢ |==> ∃ κ, interpreter_registry κ ∅.
  Proof. exact (ghost_map_alloc_empty (K:=I) (V:=interpreter_phase)). Qed.

  Lemma registry_phase κ m i p :
    interpreter_registry κ m -∗ interpreter_claim κ i p -∗ ⌜m !! i = Some p⌝.
  Proof.
    iIntros "Hm Hi". destruct p.
    - iApply (ghost_map_lookup with "Hm Hi").
    - iDestruct "Hi" as "[Hi _]". iApply (ghost_map_lookup with "Hm Hi").
    - iDestruct "Hi" as "[Hi _]". iApply (ghost_map_lookup with "Hm Hi").
    - iApply (ghost_map_lookup with "Hm Hi").
  Qed.

  Lemma registry_create κ m i :
    m !! i = None -> interpreter_registry κ m ==∗
    interpreter_registry κ (<[i := RawInterpreter]> m) ∗ interpreter_claim κ i RawInterpreter.
  Proof. intros Hfresh. iIntros "Hm". by iApply (ghost_map_insert with "Hm"). Qed.

  Lemma registry_initialize κ m i :
    interpreter_registry κ m -∗ interpreter_claim κ i RawInterpreter -∗ initialized i ==∗
    interpreter_registry κ (<[i := ReadyInterpreter]> m) ∗ interpreter_claim κ i ReadyInterpreter.
  Proof.
    iIntros "Hm Hi Hfields". iMod (ghost_map_update ReadyInterpreter with "Hm Hi") as "[Hm Hi]".
    iModIntro. by iFrame.
  Qed.

  Lemma registry_clear κ m i :
    interpreter_registry κ m -∗ interpreter_claim κ i ReadyInterpreter -∗
    (initialized i ==∗ disposable i) ==∗
    interpreter_registry κ (<[i := ClearedInterpreter]> m) ∗ interpreter_claim κ i ClearedInterpreter.
  Proof.
    iIntros "Hm [Hi Hfields] Hclear". iMod ("Hclear" with "Hfields") as "Hdone".
    iMod (ghost_map_update ClearedInterpreter with "Hm Hi") as "[Hm Hi]". iModIntro. by iFrame.
  Qed.

  Lemma registry_delete κ m i (Q : iProp Σ) :
    interpreter_registry κ m -∗ interpreter_claim κ i ClearedInterpreter -∗
    (disposable i ==∗ Q) ==∗
    interpreter_registry κ (<[i := RetiredInterpreter]> m) ∗ interpreter_claim κ i RetiredInterpreter ∗ Q.
  Proof.
    iIntros "Hm [Hi Hdone] Hdelete". iMod ("Hdelete" with "Hdone") as "HQ".
    iMod (ghost_map_update RetiredInterpreter with "Hm Hi") as "[Hm Hi]".
    iMod (ghost_map_elem_persist with "Hi") as "Hi". iModIntro. by iFrame.
  Qed.

  Lemma retired_excludes_registration κ m i :
    interpreter_registry κ m -∗ interpreter_claim κ i RetiredInterpreter -∗ ⌜m !! i ≠ None⌝.
  Proof.
    iIntros "Hm Hi". iDestruct (registry_phase with "Hm Hi") as %Hgone. iPureIntro. congruence.
  Qed.
End Interpreters.

Section Spares.
  Context {I : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ T bool}.
  Variable domain : I -> D.
  Implicit Types (γ : schedule_names) (κ : gname) (w : worker_id Native)
    (m : gmap T bool) (s : schedule Native T I D) (current t : T) (i : I).

  Definition cleared_flags κ m : iProp Σ := ghost_map_auth κ 1 m.
  Definition spare_claim γ κ w t i (cleared : bool) : iProp Σ :=
    (state_ticket γ t w i ∗ t ↪[κ] cleared)%I.

  Lemma flags_empty : ⊢ |==> ∃ κ, cleared_flags κ ∅.
  Proof. exact (ghost_map_alloc_empty (K:=T) (V:=bool)). Qed.

  Lemma spare_inactive γ κ w current i t cleared s :
    scheduler_store domain γ s -∗ running_ticket domain γ w current i -∗
    spare_claim γ κ w t i cleared -∗ ⌜unattached s t ∧ current ≠ t⌝.
  Proof.
    iIntros "Hs Hrun [Ht _]". iDestruct (running_lookup with "Hs Hrun") as %Hrunning.
    iDestruct (state_lookup with "Hs Ht") as %Hregistered.
    iDestruct "Hrun" as "(_ & Hcurrent & _)".
    iDestruct (ghost_map_elem_ne with "Hcurrent Ht") as %Hne.
    iDestruct "Hs" as "[%Hcoherent _]". iPureIntro. split; last done.
    intros worker Htarget.
    destruct (proj1 Hcoherent _ _ Htarget) as (j & _ & Hreg & _).
    destruct (registered_unique _ _ _ _ _ _ Hregistered Hreg) as [<- <-].
    apply Hne. exact (proj2 (current_unique _ _ _ _ _ eq_refl (proj1 Hrunning) Htarget)).
  Qed.

  Lemma register_spare γ κ w current i t s m status :
    outside_finalization status -> thread_homes s !! t = None -> m !! t = None ->
    scheduler_store domain γ s -∗ running_ticket domain γ w current i -∗ cleared_flags κ m ==∗
    scheduler_store domain γ (bind_thread s t w i) ∗ running_ticket domain γ w current i ∗
      cleared_flags κ (<[t := false]> m) ∗ spare_claim γ κ w t i false.
  Proof.
    iIntros (Hstatus Hfresh Hflag) "Hs (Hw & Hcurrent & Hd) Hm".
    iMod (register_state _ _ _ status t w i (WorkerAttached current) with "Hs Hw")
      as "(Hs & Hw & Ht & _)"; [done|done|discriminate|].
    iMod (ghost_map_insert t false with "Hm") as "[Hm Hflag]"; first done.
    iModIntro. by iFrame.
  Qed.

  (* A cleanup continuation can reenter on the caller's state and
     change the schedule. It cannot take ownership of this spare. *)
  Lemma reset_spare γ κ w current i t s m (Q : schedule Native T I D -> iProp Σ) :
    scheduler_store domain γ s -∗ running_ticket domain γ w current i -∗ cleared_flags κ m -∗
    spare_claim γ κ w t i false -∗
    (scheduler_store domain γ s -∗ running_ticket domain γ w current i ==∗ ∃ after,
        scheduler_store domain γ after ∗ running_ticket domain γ w current i ∗ Q after) ==∗
    ∃ after, scheduler_store domain γ after ∗ running_ticket domain γ w current i ∗
      cleared_flags κ (<[t := true]> m) ∗ spare_claim γ κ w t i true ∗ Q after.
  Proof.
    iIntros "Hs Hrun Hm [Ht Hflag] Hclear".
    iMod ("Hclear" with "Hs Hrun") as (after) "(Hs & Hrun & HQ)".
    iMod (ghost_map_update true with "Hm Hflag") as "[Hm Hflag]".
    iModIntro. iExists after. by iFrame.
  Qed.

  Lemma delete_spare γ κ w current i t s m :
    scheduler_store domain γ s -∗ running_ticket domain γ w current i -∗ cleared_flags κ m -∗
    spare_claim γ κ w t i true ==∗
    scheduler_store domain γ (retire_thread s t) ∗ running_ticket domain γ w current i ∗
      cleared_flags κ (delete t m) ∗ retired_registration (Native:=Native) (I:=I) γ t.
  Proof.
    iIntros "Hs Hrun Hm Hspare".
    iDestruct (spare_inactive with "Hs Hrun Hspare") as %[Hfree _].
    iDestruct "Hspare" as "[Ht Hflag]". iMod (ghost_map_delete with "Hm Hflag") as "Hm".
    iMod (retire_registration _ _ _ _ _ _ Hfree with "Hs Ht") as "[Hs Hgone]".
    iModIntro. by iFrame.
  Qed.

  Theorem spare_cycle γ w current i t s status :
    outside_finalization status -> thread_homes s !! t = None ->
    scheduler_store domain γ s -∗ running_ticket domain γ w current i ==∗
    ∃ after, scheduler_store domain γ after ∗ running_ticket domain γ w current i ∗
      retired_registration (Native:=Native) (I:=I) γ t ∗
      ⌜current_thread after w = Some (Some current) ∧ state_interpreter after t = None⌝.
  Proof.
    iIntros (Hstatus Hfresh) "Hs Hrun".
    iMod flags_empty as (κ) "Hm".
    iMod (register_spare γ κ w current i t s ∅ status Hstatus Hfresh with "Hs Hrun Hm")
      as "(Hs & Hrun & Hm & Hspare)"; first done.
    iMod (reset_spare _ _ _ _ _ _ _ _ (λ _, True%I) with "Hs Hrun Hm Hspare []")
      as (reset) "(Hs & Hrun & Hm & Hspare & _)".
    { iIntros "Hs Hrun". iModIntro. iExists _. by iFrame. }
    iMod (delete_spare with "Hs Hrun Hm Hspare") as "(Hs & Hrun & _ & Hgone)".
    iDestruct (running_queries with "Hs Hrun") as %[Hcurrent _].
    iDestruct (retired_no_interpreter with "Hs Hgone") as %Hnone.
    iModIntro. iExists _. by iFrame.
  Qed.
End Spares.
