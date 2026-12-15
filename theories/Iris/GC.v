From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import GC Objects Collection.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection.

Section Protocol.
  Context {Σ : gFunctors} {H W E O : Type}.
  Variable runtime : gc_state W -> option E -> iProp Σ.

  Definition control_spec op (entry : binding Σ unit bool) : iProp Σ :=
    (□ ∀ s err, runtime s err -∗ run entry tt (λ old,
      ⌜old = enabled s⌝ ∗ runtime (switch op s) err))%I.

  Variable run_cycle : cycle W.
  Definition collect_spec (entry : binding Σ unit Z) : iProp Σ :=
    (□ ∀ s err, runtime s err -∗ run entry tt (λ n,
      ∃ after, ⌜collect run_cycle s n after⌝ ∗ runtime after err))%I.

  Lemma collect_skipped entry s err :
    enabled s = false \/ collecting s = true ->
    collect_spec entry -∗ runtime s err -∗
    run entry tt (λ n, ⌜n = 0%Z⌝ ∗ runtime s err)%I.
  Proof.
    iIntros (Hidle) "#Hcollect Hs".
    iApply (run_wand with "(Hcollect Hs)"). iIntros (n) "H".
    iDestruct "H" as (after Hcycle) "Hs". apply (collect_idle _ _ _ _ Hidle) in Hcycle.
    destruct Hcycle as [-> ->]. by iFrame.
  Qed.

  Variable model : gc_model W O.
  Variable receiver : H -> O -> iProp Σ.

  Definition observation_spec field (entry : binding Σ H bool) : iProp Σ :=
    (□ ∀ p x s err, receiver p x -∗ runtime s err -∗ run entry p (λ answer,
      receiver p x ∗ ∃ after, ⌜observe model field x s answer after⌝ ∗ runtime after err))%I.

  (* The right to relink includes valid traversal fields for Track.
     A teardown token describes an allocation ready for final deletion.
     A public reference gives neither permission. *)
  Variable relinkable : bool -> H -> O -> iProp Σ.
  Variable drained : H -> O -> iProp Σ.

  Definition tracking_spec on (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p x s err, ⌜can_link model on x s⌝ -∗ relinkable on p x -∗ runtime s err -∗
       run entry p (λ _, relinkable on p x ∗
         ∃ after, ⌜update_links model on x s after⌝ ∗ runtime after err))%I.

  Definition deletion_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p x s err, ⌜untracked model x s⌝ -∗ drained p x -∗ runtime s err -∗
       run entry p (λ _, ∃ after, ⌜delete_storage model x s after⌝ ∗ runtime after err))%I.
End Protocol.

Section SavedIndicator.
  Context {Id E : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable exception_id : E -> Id.

  (* An interpreter can set the exception aside while a collection runs.
     The caller keeps its root. Thus even reentrant actions which see a
     clear indicator must preserve that object's liveness. *)
  Lemma collect_with_saved_indicator (entry : binding Σ unit Z)
      (run_cycle : cycle (object_heap Id)) s err :
    graph_state γ exception_id (payload s) err -∗
    (graph_state γ exception_id (payload s) None -∗
      run entry tt (λ n, ∃ after, ⌜collect run_cycle s n after⌝ ∗
        graph_state γ exception_id (payload after) None)) -∗
    run entry tt (λ n, ∃ after, ⌜collect run_cycle s n after⌝ ∗
      graph_state γ exception_id (payload after) err)%I.
  Proof.
    rewrite (indicator_transfer _ _ _ err).
    iIntros "[Hsaved Hs] Hcycle". iApply (run_wand with "(Hcycle Hs)").
    iIntros (n) "H". iDestruct "H" as (after Hrun) "Hs".
    iExists after. iSplit; first done. rewrite (indicator_transfer _ _ _ err). by iFrame.
  Qed.

  (* An isolated group provides one concrete implementation of a cycle
     with no finalization or callbacks. Other cycles can have different
     counts, new edges, resurrection, or changes to the enabled flag. *)
  Definition sweep (roots : gmultiset Id) : cycle (object_heap Id) :=
    λ s n k after, ∃ group, outside (λ x, x ∈ roots) group ∧
      no_external_edges (payload s) group ∧
      (∀ x d, group !! x = Some d → object_at (payload s) x d) ∧
      n = size group ∧ k = 0 ∧ after = GCState (enabled s) true (retire_group (payload s) group).

  Lemma sweep_group h roots group err :
    outside (λ x, x ∈ roots) group -> no_external_edges h group ->
    object_store γ h roots -∗ indicator_root γ exception_id err -∗ group_facts γ group ==∗
    ∃ after, ⌜collect (sweep roots) (GCState true false h) (Z.of_nat (size group)) after⌝ ∗
      graph_state γ exception_id (payload after) err ∗ retired_facts γ group.
  Proof.
    iIntros (Hroots Hedges) "Hs Herr Hgroup".
    iDestruct (group_matches with "Hs Hgroup") as %Hmatches.
    iMod (collect_group _ _ _ _ Hroots Hedges with "Hs Hgroup") as "[Hs Hretired]".
    iModIntro. iExists (GCState true false (retire_group h group)). iFrame "Hretired".
    iSplit.
    - iPureIntro. exists (size group), 0, true, (retire_group h group).
      split; first (exists group; repeat split; assumption). by rewrite Nat.add_0_r.
    - iExists roots. by iFrame.
  Qed.
End SavedIndicator.
