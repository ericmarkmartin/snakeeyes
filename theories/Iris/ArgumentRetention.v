From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge ContextActions ContextCases
  CacheProgram RootDrain LastRoot QuietPrefix ArgumentSwap RetainedSwap ArgsFinalizer ArgumentOrder ArgumentDisposal
  ArgumentRetention.
From SnakeEyes.Iris Require Import Ownership Collection RootList ExtendedCoverage RegisteredHeap.
Require SnakeEyes.Iris.RetainedSlot SnakeEyes.Iris.RegisteredAlias
  SnakeEyes.Iris.ArgumentOrder SnakeEyes.Iris.ArgumentDisposal.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Local Notation real γ η := (Iris.ArgumentOrder.state γ η).
  Definition held γ η twice alias :=
    whole γ η (heap (live_site twice) (Some (input alias)))
      (status alias) (returned alias) None.
  Definition waiting γ (alias : bool) : iProp Σ := if alias then emp%I else root γ target.

  Lemma choose γ alias :
    root γ target ∗ root γ old ⊣⊢ root γ (input alias) ∗ root γ (other alias).
  Proof. destruct alias; last done. by rewrite comm. Qed.

  (* The first external read supplies a caller-owned root. In the alias
     case this occurrence is also the loan for the C setter argument. *)
  Theorem retained twice order alias :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ root γ old ∗ root γ (input alias) ∗
      ⌜at_return order alias⌝ ∗ held γ η twice alias.
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iMod (RegisteredHeap.read γ η (live_site twice) slot original rs None
      with "[Hfacts Hw]") as "[Hw Hold]"; first by iFrame.
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
    iAssert (root γ target ∗ root γ old)%I with "[$Ht $Hold]" as "Hpair".
    iEval (rewrite (choose γ alias)) in "Hpair". iDestruct "Hpair" as "[Hy Hz]".
    iMod (RetainedSlot.retained γ η (live_site twice) model change order original
      received None (input alias) with "Hsrc Hy Hw") as "(Hsrc & Hy & Hans & Hobs & Hw)".
    - rewrite changing. apply installs.
    - done.
    - rewrite changing. destruct alias; apply saved.
    - iAssert (root γ (input alias) ∗ root γ (other alias))%I with "[$Hy $Hz]" as "Hpair".
      iEval (rewrite -(choose γ alias)) in "Hpair". iDestruct "Hpair" as "[Ht Hold]".
      iModIntro. iExists γ,η. iFrame "Hans Hold".
      iSplitL "Hsrc Ht Hrest".
      { rewrite /callers list_roots_cons list_roots_cons. by iFrame. }
      iEval (rewrite changing) in "Hobs". iEval (rewrite changing) in "Hw".
      iFrame "Hobs". by destruct alias.
  Qed.

  (* Giving back the borrowed input and replacing the field can leave
     the old tuple protected solely by the strong answer. *)
  Lemma detach γ η twice :
    root γ target -∗ root γ old -∗ held γ η twice true ==∗
    root γ target ∗ real γ η (awaiting twice AfterDrop).
  Proof.
    iIntros "Ht Hx [Hfacts Hw]".
    iMod (RegisteredAlias.release γ (before twice) η original received None
      (Some old) with "Hw Hx") as "Hw".
    iMod (RegisteredHeap.publish γ η (live_site twice) slot original published
      received None (Some target) eq_refl with "Ht [Hfacts Hw]")
      as "($ & [$ Hw] & Hold)"; first by iFrame.
    by iApply (RegisteredAlias.release γ (installed twice) η published received None
      (Some old) with "Hw Hold").
  Qed.

  Theorem resume twice order alias :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ waiting γ alias ∗ root γ old ∗
      ⌜at_return order alias⌝ ∗ real γ η (awaiting twice (outstanding alias)).
  Proof.
    iMod (retained twice order alias) as (γ η) "(Hcaller & Hold & Hans & Hobs & Hw)".
    iExists γ,η. iFrame "Hobs". destruct alias.
    - iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
      iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
      iMod (detach γ η twice with "Ht Hold Hw") as "[Ht Hw]".
      iModIntro. iFrame "Hw Hans". rewrite /callers list_roots_cons list_roots_cons. by iFrame.
    - iModIntro. iFrame "Hcaller Hold". rewrite /waiting. iFrame "Hans".
      iEval (rewrite /held delayed) in "Hw". done.
  Qed.

  Definition scheduled twice alias :=
    last_root (installed twice) (ledger (outstanding alias)) old = true ∧
    first active (ledger (outstanding alias)) (rev (items twice)) =
      Some ((if twice then [payload] else []),payload,[]).

  Theorem finish twice order alias :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ waiting γ alias ∗ retired γ old ∗
      retired γ payload ∗ ⌜at_return order alias ∧ scheduled twice alias⌝ ∗ real γ η (complete (outstanding alias)).
  Proof.
    iMod (resume twice order alias) as (γ η) "(Hcaller & Hwait & Hold & Hobs & Hw)".
    iPoseProof (ArgumentDisposal.release_step γ η twice (outstanding alias) $! old
      with "[Hold] Hw") as "H"; first by iFrame.
    iMod (ArgumentDisposal.realize_dispose γ η old _ with "H") as (_) "[[Hd Hx] Hw]".
    iModIntro. iExists γ,η. iFrame. iSplit; first done.
    iPureIntro. exact (proj2 (Iris.ArgumentOrder.checked twice (outstanding alias))).
  Qed.

  Theorem balanced twice order alias :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      ⌜at_return order alias ∧ scheduled twice alias⌝ ∗ whole γ η removed result rs None.
  Proof.
    iMod (finish twice order alias) as (γ η) "(Hcaller & Hwait & Hold & Hx & Hobs & Hw)".
    iExists γ,η. iFrame "Hcaller Hold Hx Hobs". destruct alias; first done.
    iDestruct "Hw" as "[$ Hw]".
    by iApply (RegisteredAlias.release γ removed η result rs None (Some target)
      with "Hw Hwait").
  Qed.
End Witness.
