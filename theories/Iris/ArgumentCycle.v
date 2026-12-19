From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collection Tracing ContextActions
  ContextCases ArgsFinalizer ArgumentSwap ArgumentOrder ArgumentDisposal ArgumentRescue.
Require SnakeEyes.Runtime.Finalizers SnakeEyes.Runtime.DirectFinalization.
From SnakeEyes.Iris Require Import Ownership Collection Tracing RootList
  RegisteredHeap Finalizers ArgumentOrder ArgumentRescue RescueClient.
Require SnakeEyes.Iris.RegisteredEdge SnakeEyes.Iris.RegisteredAlias
  SnakeEyes.Iris.RegisteredRetire.

Definition observed twice order :=
  path twice order ∧ entry order ∧ exit order ∧
  DirectFinalization.bit (Finalizers.retire retained) payload = true ∧
  ¬Finalizers.armed retained payload.

Lemma live_registry h :
  forall x,flags true !! x = Some false -> live h x.
Proof. intros x. rewrite /flags lookup_singleton_Some. by intros [_ ?]. Qed.

Lemma stable : Finalizers.ready retained ∧ Finalizers.retire retained = retained.
Proof. split; [intros x Hx; exfalso|by vm_compute].
  rewrite /Finalizers.armed /retained /= /flags lookup_singleton_Some in Hx. by destruct Hx.
Qed.

Section Cycle.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.

  (* Once the answer is returned, the context edge alone keeps the
     payload reachable. The cycle survives an explicit collection. *)
  Theorem survives twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ retired γ old ∗ finalized κ payload ∗
      table κ (flags true) ∗ ⌜observed twice order⌝ ∗ whole γ η linked result rs None.
  Proof.
    iMod (RescueClient.acquired twice order) as (γ η κ)
      "(Hcaller & (Hold & Htable & #Hmark & %Htiming) & %Hpath & Hx & Hfacts & Hw)".
    iMod (RegisteredAlias.release γ linked η result rs None (Some (answer order))
      with "Hw Hx") as "(Hs & Hv & He)".
    iAssert (finalizer_store γ κ retained) with "[Hs Hfacts Htable]" as "Hs".
    { iSplitL "Hs Hfacts"; first by iFrame.
      iSplitL "Htable"; first done. iPureIntro. apply live_registry. }
    iMod (finish_collection γ κ retained (proj1 stable) with "Hs") as "[Hs _]".
    iEval (rewrite (proj2 stable)) in "Hs".
    iDestruct (no_repeat with "Hs Hmark") as %Honce.
    iDestruct "Hs" as "([Hs Hfacts] & Htable & _)".
    iModIntro. iExists γ,η,κ. iFrame "Hcaller Hold Hmark Htable".
    iSplit; last by iFrame. rewrite /observed (proj2 stable). iPureIntro.
    exact (conj Hpath (conj (proj1 Htiming) (conj (proj2 Htiming) (conj (proj1 returned_once) Honce)))).
  Qed.

  (* Clearing exactly the context leaves both duplicate spare edges.
     The detached payload is now unreferenced and already finalized. *)
  Theorem clear twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      finalized κ payload ∗ table κ (flags true) ∗ ⌜observed twice order⌝ ∗
      whole γ η removed result rs None.
  Proof.
    iMod (survives twice order) as (γ η κ) "(Hcaller & Hold & Hd & Htable & Hobs & Hw)".
    iMod (RegisteredEdge.detach γ η linked src descriptor [spare] [spare] payload
      (proj1 owner_shape) eq_refl result rs None with "Hw") as "[Hw Hx]".
    iEval (rewrite (proj2 owner_shape)) in "Hw". iDestruct "Hw" as "[Hfacts Hw]".
    iMod (RegisteredAlias.release γ final η result rs None (Some payload)
      with "Hw Hx") as "Hw".
    iMod (RegisteredRetire.retire γ η final result rs None _ _
      dying (no_escape AfterDrop) with "[Hfacts Hw]") as "[Hw Hpayload]"; first by iFrame.
    iEval (rewrite exact_heap) in "Hw".
    iModIntro. iExists γ,η,κ. by iFrame.
  Qed.

  (* Instead drop the receiver itself, leaving the two-way cycle.
     Collection retires both objects without another method call. *)
  Theorem collect twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ outside ∗ retired γ old ∗ retired γ payload ∗ retired γ src ∗
      finalized κ payload ∗ table κ (flags true) ∗ ⌜observed twice order ∧
        size (Finalizers.reclaimed abandoned) = 2 ∧ ¬Finalizers.armed abandoned payload⌝ ∗
      whole γ η (<[src := None]> removed) result remaining None.
  Proof.
    iMod (survives twice order) as (γ η κ)
      "(Hcaller & Hold & #Hdone & Htable & %Hobs & Hfacts & Hw)".
    iEval (rewrite /callers list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "[Hsrc Hcaller]".
    have Hledger : rs = remaining ⊎ {[+ src +]}.
    { by rewrite /rs /callers /remaining /outside /roots list_to_set_disj_cons comm_L. }
    iEval (rewrite Hledger) in "Hw".
    iMod (RegisteredAlias.release γ linked η result remaining None (Some src)
      with "Hw Hsrc") as "(Hs & Hv & He)".
    iAssert (finalizer_store γ κ abandoned) with "[Hs Hfacts Htable]" as "Hs".
    { iSplitL "Hs Hfacts"; first by iFrame.
      iSplitL "Htable"; first done. iPureIntro. apply live_registry. }
    iDestruct (no_repeat with "Hs Hdone") as %Honce.
    iMod (finish_collection γ κ abandoned (proj1 no_new_methods) with "Hs") as
      "(([Hs Hfacts] & Htable & _) & #Hdead)".
    destruct cyclic_pair as (Hcount & Howner & Hpayload & Hgraph).
    iDestruct (retired_member _ _ _ _ Howner with "Hdead") as "#Hsrc".
    iDestruct (retired_member _ _ _ _ Hpayload with "Hdead") as "#Hx".
    iModIntro. iExists γ,η,κ. iFrame "Hcaller Hold Hx Hsrc Hdone Htable".
    iSplit; first by iPureIntro; exact (conj Hobs (conj Hcount Honce)).
    rewrite -Hgraph. iSplitL "Hfacts"; first done. iSplitL "Hs"; first done. by iFrame.
  Qed.
End Cycle.
