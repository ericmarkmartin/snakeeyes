From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing ContextEdge CacheProgram.
From SnakeEyes.Iris Require Import Ownership OperatorPhase CountedGraph CountedTransition
  EdgeInstall EdgeTransfer Collection Tracing.

Section Edge.
  Context `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable site : context_site Id.
  Local Notation src := (owner site).
  Local Notation extra := (extra_edges (baseline site)).
  Local Notation pool := (heap site).
  Local Notation row := (record site).
  Local Notation held := (accepted_ref (root γ)).

  Definition state old rs : iProp Σ :=
    (object_store γ (pool old) rs ∗ object_fact γ src 1 (row old))%I.

  Definition remainder : iProp Σ :=
    group_facts γ (delete src (records (ContextEdge.pool site))).

  (* Frame every other record, including the target when distinct.
     Neither a read nor an exchange needs write access to the target. *)
  Lemma focus old :
    group_facts γ (records (pool old)) ⊣⊢ object_fact γ src 1 (row old) ∗ remainder.
  Proof.
    rewrite /remainder /heap /group_facts /records omap_insert /=.
    by rewrite big_sepM_insert_delete.
  Qed.

  Lemma read old rs :
    state old rs ==∗ state old (register rs old) ∗ held old.
  Proof.
    iIntros "[Hs Hd]".
    destruct old as [x|]; last by iFrame.
    iDestruct (trace_valid with "Hs") as %[Hclosed _].
    iMod (root_acquire _ _ _ _ (ContextEdge.target site x Hclosed) with "Hs") as "[Hs Hx]".
    iModIntro. by iFrame.
  Qed.

  Lemma remove old rs :
    state old rs ==∗ state None (register rs old) ∗ held old.
  Proof.
    destruct old as [x|]; last by iIntros "$".
    iIntros "[Hs Hd]".
    iMod (take_edge γ (pool (Some x)) rs src (row (Some x)) [] extra x
      eq_refl with "Hs Hd") as "(Hs & Hd & Hx)".
    iEval (rewrite (erased site x)) in "Hs".
    iEval (rewrite (omitted site x)) in "Hd".
    iModIntro. by iFrame.
  Qed.

  Lemma install new rs :
    state None (register rs new) -∗ held new ==∗ state new rs.
  Proof.
    destruct new as [x|]; last by iIntros "$ _".
    iIntros "[Hs Hd] Hx".
    iEval (rewrite -(erased site x)) in "Hs".
    iEval (rewrite -(omitted site x)) in "Hd".
    iApply (give_edge γ (pool (Some x)) rs src (row (Some x)) [] extra x
      (present site _) eq_refl with "Hs Hd Hx").
  Qed.

  (* The two updates form one logical exchange. There is no callback
     between them. Only the old reference is returned to the caller
     for disposal, including when old, new or the receiver coincide. *)
  Theorem exchange old new rs :
    state old (register rs new) -∗ held new ==∗
    state new (register rs old) ∗ held old.
  Proof.
    iIntros "Hs Hnew". iMod (remove with "Hs") as "[Hs $]".
    have Hswap : register (register rs new) old = register (register rs old) new.
    { destruct old,new; simpl; multiset_solver. }
    iEval (rewrite Hswap) in "Hs". by iApply (install with "Hs Hnew").
  Qed.
End Edge.
