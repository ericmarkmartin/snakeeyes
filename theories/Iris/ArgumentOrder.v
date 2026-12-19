From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram RootDrain LastRoot QuietPrefix
  ContextEdge ContextActions ContextCases ArgumentSwap ArgsFinalizer ArgumentOrder.
From SnakeEyes.Iris Require Import Contract Realization Transfer Ownership Collection
  RootList RegisteredHeap ExtendedCoverage ArgumentSwap.
Require SnakeEyes.Iris.RegisteredAlias SnakeEyes.Iris.ArgsTeardown SnakeEyes.Iris.ArgsFinalizer
  SnakeEyes.Iris.ArgumentProtocol SnakeEyes.Iris.ArgumentServices SnakeEyes.Iris.QuietPrefix
  SnakeEyes.Iris.RootRelease.

Section Steps.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Definition state b := whole γ η (image b) (status b) (handles b) None.
  Definition own x v := (⌜v = x⌝ ∗ root γ x)%I.

  (* These indices are private to the logical bindings. A reader works
     at any boundary with an explicit arguments edge. The setter and
     the release below implement the particular path of this example. *)
  Definition get : binding Σ nat nat :=
    transfer (λ p b, (⌜p = owner (location b)⌝ ∗ root γ p ∗ state b)%I)
      (λ p b, (root γ p ∗ root γ (item b) ∗ state (copy b))%I) (λ _,item).

  Definition put : binding Σ (nat * nat) unit :=
    transfer (λ pair twice, (⌜pair = (src,target)⌝ ∗ root γ src ∗ root γ target ∗
                              state (held twice))%I)
      (λ _ twice, (root γ src ∗ root γ target ∗ state (written twice))%I) (λ _ _,tt).

  Definition drop : binding Σ nat unit :=
    transfer (λ v i, (⌜v = old⌝ ∗ root γ old ∗ state (awaiting i.1 i.2))%I)
      (λ _ i, (retired γ old ∗ state (unwound i.2))%I) (λ _ _,tt).

  Lemma realize_get : realizable get.
  Proof.
    apply transfer_realizable. iIntros (p b) "(_ & $ & Hw)".
    iMod (RegisteredHeap.read γ η (location b) slot (status b) (handles b) None
      with "Hw") as "[Hw $]". done.
  Qed.

  Lemma realize_put : realizable put.
  Proof.
    apply transfer_realizable. iIntros (pair twice) "(_ & $ & Ht & Hw)".
    iMod (RegisteredHeap.publish γ η (live_site twice) slot original published
      (register rs (Some old)) None (Some target) eq_refl with "Ht Hw")
      as "($ & [$ Hw] & Hx)".
    by iApply (RegisteredAlias.release γ (installed twice) η published
      (register rs (Some old)) None (Some old) with "Hw Hx").
  Qed.

  Lemma realize_drop : realizable drop.
  Proof.
    apply transfer_realizable. iIntros (x [twice order]) "(_ & Hold & Hw)".
    iMod (ArgsTeardown.unpack_in twice (ledger order) γ η (last_tuple order twice)
      with "Hw Hold") as "(Hw & $ & Hitems)".
    iMod (ArgsTeardown.schedule_in twice (ledger order) γ η (last_payload order)
      with "Hw Hitems") as "[Hw Hpayload]".
    by iApply (ArgsFinalizer.invoke_at (ledger order) γ η with "Hw Hpayload").
  Qed.

  Local Notation reader := (ArgumentServices.read src (λ _,True%type) (root γ src) own state get).
  Local Notation writer := (ArgumentServices.write src target (root γ src) (root γ target) state put).
  Local Notation release := (ArgumentServices.release own state (retired γ old) drop).

  Lemma read_step b : owner (location b) = src -> ⊢ reader b.
  Proof.
    iIntros (Hp) "Hp Hw". iExists b. iSplitL; first by iFrame.
    iIntros "(Hp & Hx & Hw)". by iFrame.
  Qed.

  Lemma write_step twice : ⊢ writer twice.
  Proof.
    iIntros "Hp Ht Hw". iExists twice. iSplitL; first by iFrame.
    by iIntros "$".
  Qed.

  Lemma release_step twice order : ⊢ release twice order.
  Proof.
    iIntros (v) "[-> Hx] Hw".
    iExists (twice,order). iSplitL; first by iFrame.
    by iIntros "$".
  Qed.

  Theorem run_order twice order :
    root γ src -∗ root γ target -∗ state (initial twice) -∗
    calls get put drop (λ _,True%type) order src target (λ v,root γ src ∗ root γ target ∗
      own (answer order) v ∗ retired γ old ∗ state (issued order))%I.
  Proof.
    iIntros "Hp Ht Hw". iApply (ArgumentServices.execute src target (λ _,True%type)
      (root γ src) (root γ target) own state (retired γ old) get put drop twice order
      with "[] [] [] [] Hp Ht Hw").
    - by iApply read_step.
    - iApply write_step.
    - iApply read_step. by destruct order.
    - iApply release_step.
  Qed.
End Steps.

Definition path twice order :=
  observation order (answer order) ∧
  last_root (installed twice) (ledger order) old = true ∧
  first active (ledger order) (rev (items twice)) =
    Some ((if twice then [payload] else []),payload,[]).

Lemma checked twice order : path twice order.
Proof.
  split; first by apply observation_exact.
  split; [apply last_tuple|by apply ArgsTeardown.first_payload, last_payload].
Qed.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.

  (* A realization of the entire sequence. In particular the answer
     root appears in the authoritative multiset, independently of the
     inputs, even when the new field points elsewhere. *)
  Theorem acquired twice order :
    ⊢ |==> ∃ γ η, list_roots γ callers ∗ retired γ old ∗
      ⌜path twice order⌝ ∗ root γ (answer order) ∗ state γ η (issued order).
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
    iPoseProof (run_order γ η twice order with "Hsrc Ht [Hfacts Hw]") as "H".
    { by iSplitL "Hfacts". }
    iMod (ArgumentProtocol.realize (get γ η) (put γ η) (drop γ η)
      (λ _,True%type) src target order _ (realize_get γ η) (realize_put γ η)
      (realize_drop γ η) with "H") as (v) "(Hsrc & Ht & [_ Hx] & Hold & Hw)".
    iModIntro. iExists γ,η. iFrame "Hx Hold Hw".
    iSplit; last by iPureIntro; apply checked.
    rewrite /callers list_roots_cons list_roots_cons. by iFrame.
  Qed.

  Theorem collected twice order :
    ⊢ |==> ∃ γ η, list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      ⌜path twice order⌝ ∗ RootRelease.observed γ η final rs None result.
  Proof.
    iMod (acquired twice order) as (γ η) "(Hcall & Hold & Hpath & Hx & Hw)".
    iAssert (list_roots γ [answer order])%I with "[Hx]" as "Hx".
    { rewrite /list_roots big_sepL_cons big_sepL_nil. by iFrame. }
    have Hlast := protected_answer order.
    iMod (QuietPrefix.finished γ η final result rs None [answer order] with "[Hw] Hx")
      as "[Hfacts Hw]".
    - apply first_none. constructor; [exact Hlast|constructor].
    - by rewrite pin_cons pin_empty.
    - iMod (RootRelease.collect γ η final rs None result with "Hfacts Hw") as "(Hfacts & Hw & #Hd)".
      iModIntro. iExists γ,η. iFrame "Hcall Hold Hpath".
      iSplit; first by iApply (retired_member _ _ _ _ (proj1 survives) with "Hd").
      by iFrame.
  Qed.
End Witness.
