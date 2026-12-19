From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram ContextEdge ContextActions
  ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder ArgumentRescue.
From SnakeEyes.Iris Require Import Contract Realization Ownership RootList ExtendedCoverage
  Finalizers ArgumentSwap ArgumentOrder ArgumentRescue.
Require SnakeEyes.Iris.Transfer SnakeEyes.Iris.ArgumentProtocol.

Section Client.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation at_stage := (ArgumentOrder.state γ η).
  Local Notation valid := (λ _ : nat,True%type).

  Definition dispose : binding Σ nat unit :=
    Transfer.transfer (λ v i,(⌜v = old⌝ ∗ table κ (flags false) ∗ root γ old ∗
      at_stage (awaiting i.1 i.2))%I)
      (λ _ i,(receipt γ κ i.2 ∗ at_stage (resumed i.2))%I) (λ _ _,tt).

  Lemma realize_dispose : realizable dispose.
  Proof.
    apply Transfer.transfer_realizable.
    iIntros (v [twice order]) "(_ & Htable & Hx & Hw)".
    by iApply (ArgumentRescue.transfer γ η κ twice order with "Htable Hx Hw").
  Qed.

  Lemma release_step twice order :
    table κ (flags false) -∗
    ArgumentProtocol.release dispose (at_stage (awaiting twice order))
      (at_stage (resumed order)) (own γ old) (receipt γ κ order).
  Proof.
    iIntros "Htable" (v) "[-> Hx] Hw".
    iExists (twice,order). iSplitL; first by iFrame. by iIntros "$".
  Qed.

  (* This uses the same read / write / read / drop call sequence
     as the non-resurrecting client. The late read sees a graph
     with the additional context edge and the finalized mark. *)
  Theorem run_rescue twice order :
    root γ src -∗ root γ target -∗ table κ (flags false) -∗ at_stage (initial twice) -∗
    calls (get γ η) (put γ η) dispose valid order src target (λ v,
      root γ src ∗ root γ target ∗ own γ (answer order) v ∗
      receipt γ κ order ∗ at_stage (answer_out order))%I.
  Proof.
    iIntros "Hp Ht Htable Hw".
    iApply (ArgumentProtocol.execute (get γ η) (put γ η) dispose valid src target
      (root γ src) (root γ target) (own γ old) (own γ (answer order)) (receipt γ κ order)
      order (at_stage (initial twice)) (at_stage (held twice)) (at_stage (written twice))
      (at_stage (stage twice order)) (at_stage (answer_out order))
      with "[] [] [] [Htable] Hp Ht Hw").
    - by iApply (read_step γ η (initial twice)).
    - iApply (write_step γ η twice).
    - have Ho : owner (location (second twice order)) = src by destruct order.
      iPoseProof (read_step γ η (second twice order) Ho) as "H". by destruct order.
    - iPoseProof (release_step twice order with "Htable") as "H".
      iEval (rewrite -release_at) in "H". by destruct order.
  Qed.
End Client.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat),
    !ghost_mapG Σ nat bool}.

  Theorem acquired twice order :
    ⊢ |==> ∃ γ η κ,list_roots γ callers ∗ receipt γ κ order ∗
      ⌜path twice order⌝ ∗ root γ (answer order) ∗ state γ η (answer_out order).
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iMod (initialize γ η twice with "[Hfacts Hw]") as (κ) "[Htable Hw]";
      first by iSplitL "Hfacts".
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
    iPoseProof (run_rescue γ η κ twice order with "Hsrc Ht Htable Hw") as "H".
    iMod (ArgumentProtocol.realize (get γ η) (put γ η) (dispose γ η κ)
      (λ _,True%type) src target order _ (realize_get γ η) (realize_put γ η)
      (realize_dispose γ η κ) with "H") as (v) "(Hsrc & Ht & [_ Hans] & Hr & Hw)".
    iModIntro. iExists γ,η,κ. iFrame "Hans Hr Hw".
    iSplit; last by iPureIntro; apply checked.
    rewrite /callers list_roots_cons list_roots_cons. by iFrame.
  Qed.
End Witness.
