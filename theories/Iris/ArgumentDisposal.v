From Stdlib Require Import List.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram RootDrain LastRoot
  QuietPrefix ContextEdge ContextActions ContextCases ArgumentSwap ArgsFinalizer
  ArgumentOrder ArgumentDisposal.
From SnakeEyes.Iris Require Import Contract Realization Transfer Loan Ownership Collection
  RootList RegisteredHeap ExtendedCoverage ArgumentSwap ArgumentOrder.
Require SnakeEyes.Iris.ArgumentProtocol SnakeEyes.Iris.ArgumentServices
  SnakeEyes.Iris.RegisteredRetire SnakeEyes.Iris.QuietPrefix.

Section Services.
  Context {Σ : gFunctors} {H V : Type}.
  Variable p q : H.
  Variable valid : V -> Prop.
  Variable receiver value : iProp Σ.
  Variable ref : nat -> V -> iProp Σ.
  Variable store : boundary -> iProp Σ.
  Variable receipt : iProp Σ.

  Definition release drop twice order :=
    ArgumentProtocol.release drop (store (awaiting twice order)) (store (complete order))
      (ref old) receipt.

  Theorem execute get put drop twice order :
    ArgumentServices.read p valid receiver ref store get (initial twice) -∗
    ArgumentServices.write p q receiver value store put twice -∗
    ArgumentServices.read p valid receiver ref store get (second twice order) -∗
    release drop twice order -∗ receiver -∗ value -∗ store (initial twice) -∗
    calls get put drop valid order p q (λ v,
      receiver ∗ value ∗ ref (answer order) v ∗ receipt ∗ store (issued_live order))%I.
  Proof.
    iIntros "Hsave Hset Hread Hdrop Hp Hq Hw".
    iApply (ArgumentProtocol.execute get put drop valid p q receiver value
      (ref old) (ref (answer order)) receipt order (store (initial twice))
      (store (held twice)) (store (written twice)) (store (stage twice order))
      (store (issued_live order)) with "Hsave Hset [Hread] [Hdrop] Hp Hq Hw").
    - by destruct order.
    - iEval (rewrite /release -release_at) in "Hdrop". by destruct order.
  Qed.
End Services.

Section Disposal.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation ledger_state := (ArgumentOrder.state γ η).
  Local Notation receipt := (retired γ old ∗ retired γ payload)%I.

  Theorem erase order :
    ledger_state (unwound order) ==∗ ledger_state (complete order) ∗ retired γ payload.
  Proof.
    iIntros "Hw". iMod (RegisteredRetire.retire γ η final result (ledger order) None
      _ _ dying (no_escape order) with "Hw") as "[Hw $]".
    by iEval (rewrite exact_heap) in "Hw".
  Qed.

  (* Run the existing callback and then retire its payload. The late
     getter must access the surviving exception via the smaller heap. *)
  Definition finish : binding Σ unit unit :=
    transfer (λ _ order,ledger_state (unwound order))
      (λ _ order,(ledger_state (complete order) ∗ retired γ payload)%I) (λ _ _,tt).
  Definition dispose := loan_binding (ArgumentOrder.drop γ η) finish.

  Lemma realize_dispose : realizable dispose.
  Proof.
    apply realize_loan; first apply realize_drop.
    apply transfer_realizable. intros _ order. apply erase.
  Qed.

  Lemma release_step twice order :
    ⊢ release (own γ) ledger_state receipt dispose twice order.
  Proof.
    iIntros (s) "Hs Hw".
    iPoseProof (ArgumentOrder.release_step γ η twice order with "Hs Hw") as "H".
    iApply (run_wand (ArgumentOrder.drop γ η) with "H"). iIntros ([]) "[Hold Hw]".
    iExists order. iFrame "Hw". iIntros "[$ $]". done.
  Qed.

  Theorem run_disposed twice order :
    root γ src -∗ root γ target -∗ ledger_state (initial twice) -∗
    calls (get γ η) (put γ η) dispose (λ _,True%type) order src target
      (λ v, root γ src ∗ root γ target ∗ own γ (answer order) v ∗
        receipt ∗ ledger_state (issued_live order))%I.
  Proof.
    iIntros "Hp Ht Hw".
    iApply (execute src target (λ _,True%type) (root γ src) (root γ target)
      (own γ) ledger_state receipt (get γ η) (put γ η) dispose twice order
      with "[] [] [] [] Hp Ht Hw").
    - by iApply read_step.
    - iApply write_step.
    - iApply read_step. by destruct order.
    - iApply release_step.
  Qed.
End Disposal.

Section Witness.
  Context `{!objectsG Σ nat, !ghost_varG Σ (frame nat * option nat)}.

  Theorem acquired twice order :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      ⌜path twice order⌝ ∗ root γ (answer order) ∗ state γ η (issued_live order).
  Proof.
    iMod (initialized (before twice) callers original (closed twice) (inputs twice))
      as (γ η) "(Hfacts & Hcaller & Hw)".
    iEval (rewrite /callers list_roots_cons list_roots_cons) in "Hcaller".
    iDestruct "Hcaller" as "(Hsrc & Ht & Hrest)".
    iPoseProof (run_disposed γ η twice order with "Hsrc Ht [Hfacts Hw]") as "H".
    { by iSplitL "Hfacts". }
    iMod (ArgumentProtocol.realize (get γ η) (put γ η) (dispose γ η)
      (λ _,True%type) src target order _ (realize_get γ η) (realize_put γ η)
      (realize_dispose γ η) with "H") as (v) "(Hsrc & Ht & [_ Hx] & [Hold Hd] & Hw)".
    iModIntro. iExists γ,η. iFrame "Hx Hold Hd Hw".
    iSplit; last by iPureIntro; apply checked.
    rewrite /callers list_roots_cons list_roots_cons. by iFrame.
  Qed.

  Theorem released twice order :
    ⊢ |==> ∃ γ η,list_roots γ callers ∗ retired γ old ∗ retired γ payload ∗
      ⌜path twice order⌝ ∗ whole γ η removed result rs None.
  Proof.
    iMod (acquired twice order) as (γ η) "(Hcall & Hold & Hpayload & Hpath & Hx & Hw)".
    iExists γ,η. iFrame "Hcall Hold Hpayload Hpath".
    iApply (QuietPrefix.finished γ η removed result rs None [answer order] with "[Hw] [Hx]").
    - apply first_none. constructor; [apply still_held|constructor].
    - by rewrite pin_cons pin_empty.
    - rewrite /list_roots big_sepL_cons big_sepL_nil. by iFrame.
  Qed.
End Witness.
