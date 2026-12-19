From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing LastRoot Finalizers DirectFinalization CacheProgram
  ContextEdge ContextActions ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder
  ArgumentDisposal ArgumentRescue CyclicArguments.
From SnakeEyes.Iris Require Import Ownership Collection RootList RegisteredHeap
  Finalizers CyclicArguments.
Require SnakeEyes.Iris.RegisteredFinalizer SnakeEyes.Iris.RegisteredAlias
  SnakeEyes.Iris.RegisteredEdge SnakeEyes.Iris.ArgsFinalizer.

Definition timing :=
  ¬eligible waiting payload ∧ reclaimed waiting !! payload = Some loop ∧
  bit waiting payload = false ∧ bit (start waiting payload) payload = true ∧
  bit escaped payload = true.

Section Collect.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.

  (* The cyclic collector stamps the payload and acquires its own
     root before control enters the method. Reentrant field operations
     leave this occurrence alone until the context edge is present. *)
  Lemma callback γ η κ :
    table κ (flags false) -∗ whole γ η pending published rs None ==∗
    table κ (flags true) ∗ finalized κ payload ∗
    whole γ η linked result rs None ∗ ⌜timing⌝.
  Proof.
    iIntros "Htable Hw".
    iMod (RegisteredFinalizer.begin_method γ η κ waiting published rs None payload
      eq_refl armed_live (proj1 selection) with "Htable Hw") as "(Htable & $ & Hx & Hw)".
    iEval (rewrite after_entry) in "Htable".
    iMod (ArgsFinalizer.replace_in (baseline cyclic_site) (pool cyclic_site)
      rs γ η with "Hw") as "Hw"; first by left.
    iMod (RegisteredEdge.publish γ η linked src descriptor [spare] [spare] payload
      (proj1 owner_shape) eq_refl disposed payload_root None with "Hx [Hw]") as "[Hx Hw]".
    { by rewrite (proj2 owner_shape). }
    iMod (ArgsFinalizer.finish_at rs γ η rescued with "Hw Hx") as "Hw".
    iModIntro. iFrame "Htable Hw". iPureIntro.
    destruct selection as (_ & He & Hr & Hbefore & Hduring).
    destruct first_sweep as (_ & _ & Hafter). by repeat split.
  Qed.

  Theorem survives twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ retired γ old ∗
      table κ (flags true) ∗ finalized κ payload ∗ whole γ η linked result rs None ∗
      ⌜Runtime.CyclicArguments.path twice order ∧ timing ∧ cycle waiting 0 (retire escaped)⌝.
  Proof.
    iMod (acquired twice order) as (γ η κ)
      "(Hcaller & Htable & Hold & %Hpath & Hans & Hfacts & Hw)".
    iMod (RegisteredAlias.release γ pending η published rs None (Some target)
      with "Hw Hans") as "Hw".
    iMod (callback γ η κ with "Htable [Hfacts Hw]") as "(Htable & Hdone & Hw & %Htiming)".
    { by iSplitL "Hfacts". }
    iMod (RegisteredFinalizer.complete γ η ops κ waiting escaped [payload] result
      rs None eq_refl (remaining_live linked) first_pass (stamped_ready _)
      with "Htable Hw") as "(Htable & Hw & _ & %Hpass)".
    iEval (rewrite escaped_stable) in "Hw".
    iModIntro. iExists γ,η,κ. iFrame "Hcaller Hold Htable Hdone Hw".
    iPureIntro. split; first done. split; first done.
    rewrite -(proj1 (proj2 first_sweep)). exact (proj2 Hpass).
  Qed.

  (* Clearing the context after the first collection leaves a self-
     reference. The second pass retires the payload without another
     method invocation, preserving both occurrences of the spare. *)
  Theorem collect twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      table κ (flags true) ∗ finalized κ payload ∗ whole γ η removed result rs None ∗
      ⌜Runtime.CyclicArguments.path twice order ∧ timing ∧
        cycle waiting 0 (retire escaped) ∧ ¬armed cleared payload ∧
        last_root changed rs payload = false ∧ cycle cleared 1 (retire cleared)⌝.
  Proof.
    iMod (survives twice order) as (γ η κ)
      "(Hcaller & Hold & Htable & #Hdone & Hw & (%Hpath & %Htiming & %Hfirst))".
    iMod (RegisteredEdge.detach γ η linked src descriptor [spare] [spare] payload
      (proj1 owner_shape) eq_refl result rs None with "Hw") as "[Hw Hx]".
    iEval (rewrite (proj2 owner_shape)) in "Hw". iDestruct "Hw" as "[Hfacts Hw]".
    iMod (RegisteredAlias.release γ changed η result rs None (Some payload)
      with "Hw Hx") as "Hw".
    iAssert (⌜¬armed cleared payload⌝)%I as %Honce.
    { iDestruct "Htable" as "[Htable _]".
      iDestruct (ghost_map_lookup with "Htable Hdone") as %Hmark.
      iPureIntro. by apply already_called. }
    iMod (RegisteredFinalizer.complete γ η ops κ cleared cleared [] result rs None
      eq_refl (remaining_live changed) (PassDone _ _) (stamped_ready _)
      with "Htable [Hfacts Hw]") as "(Htable & Hw & #Hdead & %Hpass)".
    { by iSplitL "Hfacts". }
    destruct second_sweep as (Hsafe & Hpayload & Hcount & Hgraph).
    iDestruct (retired_member _ _ _ _ Hpayload with "Hdead") as "#Hx".
    iEval (rewrite Hgraph) in "Hw".
    iModIntro. iExists γ,η,κ. iFrame "Hcaller Hold Hx Htable Hdone Hw".
    iPureIntro. split; first done. split; first done. split; first done.
    split; first done. split; first done. rewrite -Hcount. exact (proj2 Hpass).
  Qed.
End Collect.
