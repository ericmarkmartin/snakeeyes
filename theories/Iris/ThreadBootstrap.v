From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadBootstrap StateLifecycle.
From SnakeEyes.Iris Require Import Threads StateRegistry.

Section Initialization.
  Context {I : Type} `{Countable Native, Countable T, Countable D,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T)}.
  Variable domain : I -> D.
  Implicit Types (w : worker_id Native) (t : T) (i : I).

  (* Fresh names scope the scheduler tickets to this process and run.
     A previous runtime's saved states grant no access to this store. *)
  Lemma bootstrap_schedule w t i :
    ⊢ |==> ∃ γ, scheduler_store domain γ (initial_schedule domain w t i) ∗
      running_ticket domain γ w t i.
  Proof.
    iMod (ghost_map_alloc {[native_id w := WorkerSlot (generation w) (WorkerAttached t)]})
      as (workers) "[Hworkers Hw]".
    iMod (ghost_map_alloc {[t := Some (ThreadHome w i)]}) as (states) "[Hstates Ht]".
    iMod (ghost_map_alloc {[domain i := Some t]}) as (domains) "[Hdomains Hd]".
    iModIntro. iExists (ScheduleNames workers states domains).
    rewrite !big_sepM_singleton /scheduler_store /running_ticket /worker_ticket /state_ticket
      /domain_ticket /=.
    iFrame. iPureIntro. apply initial_coherent.
  Qed.

  Context `{Countable I, !ghost_mapG Σ I interpreter_phase}.
  Variable initialized disposable : I -> iProp Σ.

  Lemma bootstrap_interpreter i :
    initialized i ==∗ ∃ κ, interpreter_registry κ {[i := ReadyInterpreter]} ∗
      interpreter_claim initialized disposable κ i ReadyInterpreter.
  Proof.
    iIntros "Hi". iMod registry_empty as (κ) "Hregistry".
    iMod (registry_create initialized disposable κ ∅ i with "Hregistry") as "[Hregistry HiRaw]";
      first done.
    iMod (registry_initialize with "Hregistry HiRaw Hi") as "[Hregistry Hi]".
    iModIntro. iExists κ. rewrite insert_insert_eq. by iFrame.
  Qed.

  Lemma bootstrap_main w t i :
    initialized i ==∗ ∃ γ κ,
      scheduler_store domain γ (initial_schedule domain w t i) ∗ running_ticket domain γ w t i ∗
      interpreter_registry κ {[i := ReadyInterpreter]} ∗
      interpreter_claim initialized disposable κ i ReadyInterpreter.
  Proof.
    iIntros "Hi". iMod (bootstrap_schedule w t i) as (γ) "[Hs Hrun]".
    iMod (bootstrap_interpreter i with "Hi") as (κ) "[Hphase Hready]".
    iModIntro. iExists γ, κ. by iFrame.
  Qed.
End Initialization.
