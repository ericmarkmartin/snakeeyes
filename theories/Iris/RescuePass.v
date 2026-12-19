From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Finalizers ContextActions ContextCases
  ArgsFinalizer ArgumentRescue CyclicArguments RescuePass.
Require SnakeEyes.Runtime.GC.
From SnakeEyes.Iris Require Import Contract Realization Ownership Collection RootList
  RegisteredHeap Finalizers CyclicArguments CyclicRescue CollectorPass.
Require SnakeEyes.Iris.GC SnakeEyes.Iris.RegisteredEdge SnakeEyes.Iris.RegisteredFinalizer
  SnakeEyes.Iris.RegisteredAlias.

(* Use a single registry and preserve the direct graph resources across
   any number of collections, including idle and recursive requests. *)
Section Driver.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η κ : gname.

  Definition report i : iProp Σ :=
    match i with
    | Awaiting => emp
    | Revived | Detached => Finalizers.finalized κ payload ∗ ⌜timing⌝
    | Retired => Finalizers.finalized κ payload ∗ ⌜timing⌝ ∗ retired γ payload
    end%I.

  Definition stage i :=
    (table κ (finalizers (world i)) ∗
      whole γ η (graph (world i)) (if i is Awaiting then published else result) rs None ∗
      report i)%I.

  Lemma rescue : stage Awaiting ==∗ stage Revived.
  Proof.
    iIntros "(Htable & Hw & _)".
    iMod (CyclicRescue.callback γ η κ with "Htable Hw") as "(Htable & Hdone & Hw & Htiming)".
    iMod (RegisteredFinalizer.complete γ η ops κ waiting escaped [payload] result
      rs None eq_refl (remaining_live linked) first_pass (stamped_ready _)
      with "Htable Hw") as "(Htable & Hw & _)".
    iEval (rewrite escaped_stable) in "Hw". by iFrame.
  Qed.

  (* The intervening field clear returns the context occurrence to
     the caller. The loop still protects it from a direct last drop. *)
  Definition releasing :=
    (table κ (flags true) ∗ whole γ η changed result payload_root None ∗ report Detached)%I.

  Lemma detach_context : stage Revived ==∗ releasing ∗ root γ payload.
  Proof.
    iIntros "(Htable & Hw & Hdone)".
    iMod (RegisteredEdge.detach γ η linked src descriptor [spare] [spare] payload
      (proj1 owner_shape) eq_refl result rs None with "Hw") as "[Hw Hx]".
    iEval (rewrite (proj2 owner_shape)) in "Hw".
    iModIntro. by iFrame "Htable Hw Hdone Hx".
  Qed.

  Lemma dispose_context : releasing -∗ root γ payload ==∗ stage Detached.
  Proof.
    iIntros "(Htable & [Hfacts Hw] & Hdone) Hx".
    iMod (RegisteredAlias.release γ changed η result rs None (Some payload)
      with "Hw Hx") as "Hw".
    iModIntro. iFrame "Htable Hdone". by iFrame.
  Qed.

  Lemma detach : stage Revived ==∗ stage Detached.
  Proof.
    iIntros "Hs".
    iMod (detach_context with "Hs") as "[Hs Hx]".
    by iApply (dispose_context with "Hs Hx").
  Qed.

  Lemma retire : stage Detached ==∗ stage Retired.
  Proof.
    iIntros "(Htable & Hw & Hdone & Htiming)".
    iMod (RegisteredFinalizer.complete γ η ops κ cleared cleared [] result rs None
      eq_refl (remaining_live changed) (PassDone _ _) (stamped_ready _)
      with "Htable Hw") as "(Htable & Hw & #Hdead & _)".
    destruct second_sweep as (_ & Hpayload & _ & Hgraph).
    iDestruct (retired_member _ _ _ _ Hpayload with "Hdead") as "#Hx".
    iEval (rewrite Hgraph) in "Hw".
    iModIntro. by iFrame "Htable Hw Hdone Htiming Hx".
  Qed.

  Lemma update i : stage i ==∗ stage (next i).
  Proof.
    destruct i; [apply rescue|by iIntros "$"|apply retire|by iIntros "$"].
  Qed.

  Variable controls : bool -> bool -> iProp Σ.
  Definition service := entry stage controls next count.
  Lemma realize : realizable service.
  Proof. apply realize_entry,update. Qed.

  Context {E : Type}.
  Variable indicator : option E -> iProp Σ.
  Definition state := runtime world stage controls indicator.

  Theorem contract :
    ⊢ Iris.GC.collect_spec state (traced_cycle ops) service.
  Proof.
    apply implementation. intros i. by apply RescuePass.active.
  Qed.
  Lemma expose_state i err :
    state (GC.GCState true false (world i)) err ⊣⊢
      controls true false ∗ stage i ∗ indicator err.
  Proof.
    rewrite /state /runtime /=. by rewrite (expose world stage i injective).
  Qed.

  Lemma run_active i err binding :
    Iris.GC.collect_spec state (traced_cycle ops) binding -∗
    controls true false -∗ stage i -∗ indicator err -∗
    run binding tt (λ n, ⌜n = Z.of_nat (count i)⌝ ∗
      controls true false ∗ stage (next i) ∗ indicator err)%I.
  Proof.
    iIntros "#Hcollect Hc Hs He".
    iPoseProof ("Hcollect" $! (GC.GCState true false (world i)) err
      with "[Hc Hs He]") as "H".
    { rewrite expose_state. by iFrame. }
    iApply (run_wand with "H"). iIntros (n) "H".
    iDestruct "H" as (after Hout) "Hs".
    apply RescuePass.active in Hout as [-> ->]. iEval (rewrite expose_state) in "Hs".
    by iFrame.
  Qed.

  Theorem execute i err :
    controls true false -∗ stage i -∗ indicator err ==∗
      ∃ n, ⌜n = Z.of_nat (count i)⌝ ∗
        controls true false ∗ stage (next i) ∗ indicator err.
  Proof.
    iIntros "Hc Hs He". iApply (realize tt).
    iApply (run_active with "[] Hc Hs He"). iApply contract.
  Qed.
End Driver.
