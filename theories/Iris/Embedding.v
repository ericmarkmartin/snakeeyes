From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata Preconfiguration Embedding.
From SnakeEyes.Iris Require Import Contract Preconfiguration.

(* The host owns the preconfiguration storage between runs. The main
   thread and runtime resources replace it during a run. A reservation
   covers fatal startup errors for clients requiring a normal return. *)
Record process_ops (Σ : gFunctors) (W T I : Type) := ProcessOps {
  permission : iProp Σ;
  configured : paths -> iProp Σ;
  inactive : bool -> W -> iProp Σ;
  safe_start : bool -> paths -> W -> iProp Σ;
  main : T -> I -> W -> iProp Σ
}.
Arguments ProcessOps {Σ W T I} _ _ _ _ _.
Arguments permission {Σ W T I} _.
Arguments configured {Σ W T I} _.
Arguments inactive {Σ W T I} _.
Arguments safe_start {Σ W T I} _.
Arguments main {Σ W T I} _.

Definition default_signals (_ : unit) (signals : bool) := signals = true.

Section Process.
  Context {Σ : gFunctors} {W T I F : Type}.
  Variable m : embedding W T I F.
  Variable ops : process_ops Σ W T I.
  Implicit Types (s next : mode T I) (w after : W).

  Definition process s w : iProp Σ :=
    (⌜consistent m s w⌝ ∗
      match s with
      | Dormant stale settings => permission ops ∗ configured ops settings ∗ inactive ops stale w
      | Online t i => main ops t i w
      end)%I.

  Definition reservation signals s w : iProp Σ :=
    match s with
    | Dormant _ settings => safe_start ops signals settings w
    | Online _ _ => emp%I
    end.

  Definition start_spec {A} (decode : A -> bool -> Prop) (entry : binding Σ A unit) : iProp Σ :=
    (□ ∀ a signals s w, ⌜decode a signals⌝ -∗ process s w -∗ reservation signals s w -∗
      run entry a (λ _, ∃ next after, ⌜initialize m signals s w next after⌝ ∗ process next after))%I.

  (* A failing flush is a host status. Both finish functions consume
     the live interpreter and return the preconfiguration permission. *)
  Definition finish_spec (entry : binding Σ unit bool) : iProp Σ :=
    (□ ∀ s w, process s w -∗ run entry tt (λ failed,
      ∃ next after, ⌜finalize m s w failed next after⌝ ∗ process next after))%I.

  Lemma run_start {A} decode entry (a : A) signals stale settings w :
    decode a signals -> start_spec decode entry -∗
    process (Dormant stale settings) w -∗ safe_start ops signals settings w -∗
    run entry a (λ _, ∃ t i after, ⌜startup m signals settings w t i after⌝ ∗
      process (Online t i) after)%I.
  Proof.
    iIntros (Hdecode) "#Hapi Hstate Hsafe".
    iApply (run_wand with "(Hapi [//] Hstate Hsafe)").
    iIntros (_) "H". iDestruct "H" as (next after (t & i & -> & Hstart)) "Hmain".
    iExists t, i, after. by iFrame.
  Qed.

  Lemma run_reinitialize {A} decode entry (a : A) signals t i w :
    decode a signals -> start_spec decode entry -∗ process (Online t i) w -∗
    run entry a (λ _, process (Online t i) w).
  Proof.
    iIntros (Hdecode) "#Hapi Hmain".
    iApply (run_wand with "(Hapi [//] Hmain [])"); first done.
    iIntros (_) "H". by iDestruct "H" as (next after [-> ->]) "H".
  Qed.

  Definition cycle_post settings w failed :=
    (∃ after, ⌜cycle m settings w failed after⌝ ∗
      process (Dormant true (path_state m after)) after)%I.

  Theorem run_cycle {A} decode first again finish (a : A) stale settings w :
    decode a false ->
    start_spec decode first -∗ start_spec default_signals again -∗ finish_spec finish -∗
    process (Dormant stale settings) w -∗ safe_start ops false settings w -∗
    run first a (λ _, run again tt (λ _, run finish tt (cycle_post settings w))).
  Proof.
    iIntros (Hdecode) "Hfirst Hagain #Hfinish Hstate Hsafe".
    iPoseProof (run_start decode first a false stale settings w Hdecode
      with "Hfirst Hstate Hsafe") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (t i active Hstart) "Hmain".
    iPoseProof (run_reinitialize default_signals again tt true t i active eq_refl
      with "Hagain Hmain") as "H".
    iApply (run_wand with "H"). iIntros (_) "Hmain".
    iApply (run_wand with "(Hfinish Hmain)"). iIntros (failed) "H".
    iDestruct "H" as (next after [Hstop ->]) "Hstate".
    iExists after. iFrame. iPureIntro. by exists t,i,active.
  Qed.

  Definition repeated_post s w failed :=
    (⌜failed = false⌝ ∗ ∃ hidden next after,
        ⌜finalize m s w hidden next after⌝ ∗ process next after)%I.

  Lemma run_repeated first second s w :
    finish_spec first -∗ finish_spec second -∗ process s w -∗
    run first tt (λ _, run second tt (repeated_post s w)).
  Proof.
    iIntros "#Hfirst #Hsecond Hstate".
    iApply (run_wand with "(Hfirst Hstate)"). iIntros (hidden) "H".
    iDestruct "H" as (next after Hdone) "Hstate".
    have Hstopped := already_finalized _ _ _ _ _ _ Hdone.
    destruct next as [stale settings|t i]; last by destruct Hstopped as [_ Hbad].
    iApply (run_wand with "(Hsecond Hstate)").
    iIntros (failed) "H". iDestruct "H" as (final last (-> & -> & ->)) "Hstate".
    iSplit; first done. iExists hidden, (Dormant stale settings), after. by iFrame.
  Qed.

  Context {P : Type}.
  Variable source : P -> option text -> iProp Σ.
  Variable duplicate : selection -> paths -> text -> iProp Σ.

  (* No loan of the old installed paths survives startup. The caller's
     independent source remains available. *)
  Lemma run_configured which put start p input stale settings w :
    set_spec (permission ops) (configured ops) source duplicate which put -∗
    start_spec default_signals start -∗
    process (Dormant stale settings) w -∗ source p input -∗ space duplicate which input settings -∗
    safe_start ops true (set which input settings) w -∗
    run put p (λ _, run start tt (λ _, source p input ∗ ∃ t i after,
      ⌜startup m true (set which input settings) w t i after⌝ ∗ process (Online t i) after)%I).
  Proof.
    iIntros "#Hput Hstart [%Hready H] Hp Hdup Hsafe".
    iDestruct "H" as "(Hperm & Hconfig & Hoff)".
    iApply (run_wand with "(Hput Hperm Hconfig Hp Hdup)").
    iIntros (_) "(Hperm & Hconfig & Hp)".
    iPoseProof (run_start default_signals start tt true stale (set which input settings) w eq_refl
      with "Hstart [Hperm Hconfig Hoff] Hsafe") as "H".
    { rewrite /process /=. by iFrame. }
    iApply (run_wand with "H"). iIntros (_) "H". by iFrame.
  Qed.
End Process.

Section Observe.
  Context {Σ : gFunctors} {X : Type}.
  Variable position : X -> point.
  Variable view : X -> iProp Σ.
  (* The read right can also be lent to callbacks during shutdown. *)
  Definition query_spec which (entry : binding Σ unit Z) :=
    (□ ∀ x, view x -∗ run entry tt (λ n, ⌜n = flag which (position x)⌝ ∗ view x))%I.

  Lemma run_probe initialized finalizing x :
    query_spec IsInitialized initialized -∗ query_spec IsFinalizing finalizing -∗ view x -∗
    run initialized tt (λ n, ⌜n = flag IsInitialized (position x)⌝ ∗
      match position x with
      | Initialized => view x
      | _ => run finalizing tt (λ v, ⌜v = indicator (position x)⌝ ∗ view x)
      end)%I.
  Proof.
    iIntros "#Hi #Hf Hview". iApply (run_wand with "(Hi Hview)").
    iIntros (n) "[$ Hview]". destruct (position x) eqn:Hpoint; try done;
      iApply (run_wand with "(Hf Hview)"); iIntros (v) "[%Hv $]"; by rewrite Hpoint in Hv.
  Qed.
End Observe.
