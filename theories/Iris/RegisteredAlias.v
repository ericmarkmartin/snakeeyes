From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Reference OptionalObject
  GraphHandles GraphRoots GraphTransition CountedGraph CountedTransition RegisteredRoots
  PrivateReply.
Require SnakeEyes.Iris.RegisteredPut.

(* Lift the graph's nullable reference primitives to the ledger that
   separates the pending exception from the caller's occurrences.
   Deletion here defers collection and does not run a callback. *)
Section Alias.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable h : object_heap Id.
  Variable η : gname.
  Local Notation state := (counted γ h η).
  Local Notation held := (accepted_ref (root γ)).
  Local Notation hidden := (private_roots γ h η).

  Lemma pin s rs err v :
    available h v -> state s rs err -∗
    run (graph_pin γ) v (λ r,⌜r = v⌝ ∗ held r ∗ state s (register rs r) err)%I.
  Proof.
    destruct v as [x|]; last by iIntros (_) "$".
    iIntros (Hx) "(Hs & Hv & He)". iApply (run_pin _ _ _ _ _ Hx with "Hs").
    iIntros "Hs Hx". rewrite /counted register_indicator. by iFrame.
  Qed.

  Lemma unpin s rs err v :
    state s (register rs v) err -∗ held v -∗
    run (graph_drop γ) v (λ _,state s rs err).
  Proof.
    destruct v as [x|]; last by iIntros "$ _".
    iIntros "(Hs & Hv & He) Hx". iApply (run_drop with "Hs Hx").
    iIntros "Hs". iEval (rewrite indicator_drop) in "Hs". by iFrame.
  Qed.

  Lemma promote_api :
    ⊢ promote_spec hidden (@eq (option Id)) (graph_handle γ)
      (λ _,live h) (λ _ x,x) (graph_pin γ).
  Proof.
    iIntros "!>" (v item s err Hcur) "H". iDestruct "H" as (rs) "Hw".
    have [-> Havailable] : v = item ∧ available h item.
    { destruct item; simpl in *; naive_solver. }
    iPoseProof (pin _ _ _ _ Havailable with "Hw") as "H".
    iApply (run_wand (graph_pin γ) with "H"). iIntros (r) "(-> & Hx & Hw)".
    iSplitL "Hx"; last by iExists _.
    destruct item as [x|]; last done. iExists x. by iFrame.
  Qed.

  Lemma release_api :
    ⊢ release_spec hidden (@eq (option Id)) (graph_handle γ)
      (λ _ _ before after, after = before) (graph_drop γ).
  Proof.
    iIntros "!>" (v item s err) "Hx H". iDestruct "H" as (rs) "Hw".
    iDestruct (reference_exact γ item v with "Hx") as "[-> Hx]".
    iAssert (held item) with "[Hx]" as "Hx"; first by destruct item.
    iDestruct (registered_extra γ h η s rs err item with "Hw Hx") as %Heq.
    remember (without_root rs item) as base eqn:Hbase. clear Hbase. subst rs.
    iPoseProof (unpin with "Hw Hx") as "H".
    iApply (run_wand (graph_drop γ) with "H"). iIntros (_) "Hw".
    iExists s. iSplit; first by destruct item. by iExists base.
  Qed.

  Lemma copy s rs err v :
    held v -∗ state s rs err ==∗ held v ∗ held v ∗ state s (register rs v) err.
  Proof.
    iIntros "Hx Hw". iAssert (⌜available h v⌝)%I as %Hlive.
    { destruct v; last done. iDestruct "Hw" as "[Hs _]". by iApply (root_live with "Hs Hx"). }
    iPoseProof (pin _ _ _ _ Hlive with "Hw") as "H".
    iMod (realize_pin γ v _ with "H") as (r) "(-> & $ & $)". by iFrame.
  Qed.

  Lemma release s rs err v :
    state s (register rs v) err -∗ held v ==∗ state s rs err.
  Proof.
    iIntros "Hw Hx". iPoseProof (unpin with "Hw Hx") as "H".
    iMod (realize_drop γ v _ with "H") as (_) "$". done.
  Qed.

  Lemma raise_copy s rs err :
    held err -∗ state s rs None ==∗ held err ∗ state s rs err.
  Proof.
    iIntros "Hx Hw". iMod (copy with "Hx Hw") as "($ & He & Hw)".
    iMod (RegisteredPut.transfer γ h η s rs None err with "Hw He") as "[_ $]". done.
  Qed.
End Alias.
