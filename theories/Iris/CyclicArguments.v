From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram ContextEdge ContextActions
  ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder ArgumentRescue CyclicArguments.
From SnakeEyes.Iris Require Import Contract Realization Transfer Ownership Collection RootList
  RegisteredHeap ExtendedCoverage Finalizers ArgumentSwap ArgumentOrder.
Require SnakeEyes.Iris.RegisteredAlias SnakeEyes.Iris.RegisteredFinalizer
  SnakeEyes.Iris.ArgumentProtocol
  SnakeEyes.Iris.TupleRelease SnakeEyes.Iris.QuietPrefix.

Section Client.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation at_stage := (ArgumentOrder.state γ η).
  Local Notation valid := (λ _ : nat,True%type).

  Definition put : binding Σ (nat * nat) unit :=
    transfer (λ pair twice, (⌜pair = (src,target)⌝ ∗ root γ src ∗ root γ target ∗
                              at_stage (held twice))%I)
      (λ _ twice, (root γ src ∗ root γ target ∗ at_stage (written twice))%I) (λ _ _,tt).

  Definition drop : binding Σ nat unit :=
    transfer (λ v i, (⌜v = old⌝ ∗ root γ old ∗ at_stage (awaiting i.1 i.2))%I)
      (λ _ i, (retired γ old ∗ at_stage (resumed i.2))%I) (λ _ _,tt).

  Lemma realize_put : realizable put.
  Proof.
    apply transfer_realizable. iIntros (pair twice) "(_ & $ & Ht & Hw)".
    iMod (RegisteredHeap.publish γ η (live_site twice) slot original published
      (register rs (Some old)) None (Some target) eq_refl with "Ht Hw")
      as "($ & [$ Hw] & Hx)".
    by iApply (RegisteredAlias.release γ (installed twice) η published
      (register rs (Some old)) None (Some old) with "Hw Hx").
  Qed.

  (* The tuple itself dies, but its payload has a self-edge. The
     reverse queue drains with no last release, even with two aliases. *)
  Lemma realize_drop : realizable drop.
  Proof.
    apply transfer_realizable. iIntros (x [twice order]) "(_ & Hold & Hw)".
    iMod (TupleRelease.transfer_counted γ η (installed twice) published
      (ledger order) None old _ _ (shape twice) (last_tuple twice order)
      with "Hw Hold") as "(Hw & $ & Hitems)".
    iEval (rewrite empty_slot) in "Hw".
    by iApply (QuietPrefix.finished γ η pending published (ledger order) None
      (rev (items twice)) (quiet twice order) with "Hw Hitems").
  Qed.

  Lemma release_step twice order :
    ⊢ ArgumentProtocol.release drop (at_stage (awaiting twice order))
      (at_stage (resumed order)) (own γ old) (retired γ old).
  Proof.
    iIntros (v) "[-> Hx] Hw".
    iExists (twice,order). iSplitL; first by iFrame. by iIntros "$".
  Qed.

  Theorem run_order twice order :
    root γ src -∗ root γ target -∗ at_stage (initial twice) -∗
    calls (get γ η) put drop valid order src target (λ v,
      root γ src ∗ root γ target ∗ own γ target v ∗
      retired γ old ∗ at_stage issued)%I.
  Proof.
    iIntros "Hp Ht Hw".
    iApply (ArgumentProtocol.execute (get γ η) put drop valid src target
      (root γ src) (root γ target) (own γ old) (own γ target) (retired γ old)
      order (at_stage (initial twice)) (at_stage (held twice)) (at_stage (written twice))
      (at_stage (stage twice order)) (at_stage issued) with "[] [] [] [] Hp Ht Hw").
    - by iApply (read_step γ η (initial twice)).
    - iIntros "Hp Ht Hw". iExists twice. iSplitL; first by iFrame. by iIntros "$".
    - have Ho : owner (location (second twice order)) = src by destruct order.
      iPoseProof (read_step γ η (second twice order) Ho) as "H". by destruct order.
    - iPoseProof (release_step twice order) as "H".
      iEval (rewrite -release_at) in "H". by destruct order.
  Qed.
End Client.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.

  (* Arm before the call and retain the same registry across all
     transitions. The old tuple is already retired at API return,
     and the caller owns two separate occurrences of target. *)
  Theorem acquired twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ table κ (flags false) ∗ retired γ old ∗
      ⌜CyclicArguments.path twice order⌝ ∗ root γ target ∗ state γ η issued.
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iMod (RegisteredFinalizer.arm_first γ η (before twice) original rs None
      payload (present_initial twice) with "[Hfacts Hw]") as (κ) "[Htable Hw]".
    { by iSplitL "Hfacts". }
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
    iPoseProof (run_order γ η twice order with "Hsrc Ht Hw") as "H".
    iMod (ArgumentProtocol.realize (get γ η) (put γ η) (drop γ η)
      (λ _,True%type) src target order _ (realize_get γ η) (realize_put γ η)
      (realize_drop γ η) with "H") as (v) "(Hsrc & Ht & [_ Hans] & Hold & Hw)".
    iModIntro. iExists γ,η,κ. iSplitL "Hsrc Ht Hrest".
    { rewrite /callers list_roots_cons list_roots_cons. by iFrame. }
    iFrame "Hans Hold Hw Htable". iPureIntro. apply CyclicArguments.checked.
  Qed.
End Witness.
