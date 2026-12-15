From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads StateLifecycle ThreadShutdown
  ExitCallbacks.
From SnakeEyes.Iris Require Import Contract ThreadIdentity Threads ThreadShutdown InterpreterRun
  ExitCallbacks ExitStorage.

Section RuntimeExit.
  Context {W F I : Type} `{Countable Native, Countable T, Countable D, Countable I,
    !ghost_mapG Σ Native (worker_slot T), !ghost_mapG Σ T (option (thread_home Native I)),
    !ghost_mapG Σ D (option T), !ghost_mapG Σ I interpreter_phase,
    !ghost_varG Σ execution_stage, !ghost_mapG Σ nat (option F)}.
  Variable domain : I -> D.
  Variable initialized disposable : I -> iProp Σ.
  Variable ops : exit_model W F.
  Variable host stopped : W -> iProp Σ.
  Variable completed : F -> iProp Σ.
  Variable execute pop : binding Σ F unit.
  Variable flush close : binding Σ unit unit.
  Variable close_runtime : W -> W -> Prop.

  Definition close_spec : iProp Σ :=
    (□ ∀ w, ⌜exit_stack ops w = []⌝ -∗ host w -∗
       run close tt (λ _, ∃ after, ⌜close_runtime w after⌝ ∗ stopped after))%I.

  Definition ran_callbacks log w : iProp Σ :=
    (∃ drained after, ⌜drain ops w drained /\ close_runtime drained after⌝ ∗ stopped after ∗
      results completed (exit_stack ops w) ∗ archive log (exit_stack ops w) ∗ sealed log)%I.

  (* The interpreter is gone when process callbacks run. Only after
     their flush and the final runtime operation do we finish the
     process stage. This step begins after interpreter exit handlers. *)
  Theorem shutdown_with_callbacks process interpreter γ κ s m worker t i log w :
    status_control process interpreter (RunStatus Serving Serving) -∗
    running_guard process interpreter (1/2) -∗
    main_running domain initialized disposable γ κ s m worker t i -∗
    (initialized i ==∗ disposable i) -∗
    (disposable i ==∗ host w ∗ stack_store ops host completed execute log (exit_stack ops w)) -∗
    pop_spec ops host pop -∗ flush_spec ops host flush -∗ close_spec ==∗
    drain_wp execute pop flush (exit_stack ops w)
      (run close tt (λ _, |==> finalized process interpreter ∗
        main_retired domain initialized disposable γ κ s m worker t i ∗ ran_callbacks log w))%I.
  Proof.
    iIntros "[Hp Hk] [HguardP HguardK] (%Hquiet & Hs & Hrun & Hm & Hi)
      Hclear Hdispose Hpop Hflush #Hclose".
    iMod (begin_finalization with "Hp HguardP") as "Hp".
    iMod (begin_finalization with "Hk HguardK") as "Hk".
    iMod (shutdown_main domain initialized disposable γ κ s m worker t i _ Hquiet
      with "Hs Hrun Hm Hi Hclear Hdispose") as "(Hretired & Hw & Hstack)".
    iMod (finish_finalization with "Hk") as "Hk".
    iMod (seal_stack with "Hstack") as "(Harchive & Hsealed & Hjobs)".
    iModIntro. iApply (drain_continuation ops host completed execute pop flush _ _ _ eq_refl
      with "Hpop Hflush Hjobs Hw [Hp Hk Hretired Harchive Hsealed]").
    iIntros (drained Hdrain) "Hresults Hw".
    have Hempty := ExitCallbacks.drained ops w drained Hdrain.
    iApply (run_wand with "(Hclose [//] Hw)"). iIntros (?) "H".
    iDestruct "H" as (after Hclosed) "Hafter".
    iMod (finish_finalization with "Hp") as "Hp". iModIntro.
    iFrame "Hp Hk Hretired". iExists drained, after. by iFrame.
  Qed.
End RuntimeExit.
