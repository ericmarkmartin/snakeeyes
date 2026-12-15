From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadAPI StateLifecycle
  ThreadBootstrap ForkHooks ForkRecovery.
From SnakeEyes.Iris Require Import Threads StateRegistry ThreadBootstrap ForkHooks.

Section Recovery.
  Context {W I O C E : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase,
    !ghost_varG Σ process_phase}.
  Variable threads : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : lifecycle W T I O C E.
  Variable initialized disposable : I -> iProp Σ.

  (* The host supplies a rebuilt interpreter in the child continuation.
     This profile applies if cleanup and hooks leave only the surviving
     thread. Fresh ghost names isolate it from pre-fork scheduler tickets. *)
  Lemma restart_child γ t i w :
    quiet_child threads worker ops t i w ->
    process_control γ (Awaiting ChildFork) -∗ process_ticket γ (Awaiting ChildFork) -∗
    initialized i ==∗ ∃ δ κ,
      process_control γ Available ∗ process_ticket γ Available ∗
      scheduler_store (lock_domain threads) δ (schedule_of threads w) ∗
      running_ticket (lock_domain threads) δ worker t i ∗
      interpreter_registry κ {[i := ReadyInterpreter]} ∗
      interpreter_claim initialized disposable κ i ReadyInterpreter ∗
      ⌜active threads worker ops t i w⌝.
  Proof.
    iIntros (Hready) "Ha Hb Hi".
    iMod (bootstrap_main (lock_domain threads) initialized disposable worker t i with "Hi")
      as (δ κ) "(Hs & Hrun & Hregistry & Hi)".
    iMod (resume_process with "Ha Hb") as "[Ha Hb]".
    iModIntro. iExists δ, κ. rewrite (proj1 Hready). iFrame.
    iPureIntro. by apply child_active.
  Qed.
End Recovery.
