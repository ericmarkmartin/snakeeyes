From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing.
From SnakeEyes.Iris Require Import Ownership Collection Tracing GraphBootstrap CountedTransition.

Section Start.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable s : S.
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation store γ η := (counted γ pool η).

  (* Initialize an exact ledger before interpreting any callbacks.
     The initial graph may contain retired objects and repeated roots. *)
  Lemma start_counted rs :
    heap_closed pool -> rooted pool rs ->
    ⊢ |==> ∃ γ η, facts γ ∗ prior_retirements γ pool ∗
      ([∗ mset] x ∈ rs, root γ x) ∗ store γ η s rs None.
  Proof.
    iIntros (Hclosed Hlive).
    iMod (bootstrap_graph pool rs Hclosed Hlive) as (γ) "([Hs Hfacts] & Hprior & Hroots)".
    iMod (ghost_var_alloc (s,(None : option Id))) as (η) "Hv".
    iModIntro. iExists γ,η. iFrame "Hfacts Hprior Hroots". by iFrame.
  Qed.

  Corollary start_one x :
    heap_closed pool -> live pool x ->
    ⊢ |==> ∃ γ η, facts γ ∗ root γ x ∗ store γ η s {[+ x +]} None.
  Proof.
    iIntros (Hclosed Hx).
    have Hlive : rooted pool {[+ x +]} by intros y; rewrite gmultiset_elem_of_singleton; intros ->.
    iMod (start_counted _ Hclosed Hlive) as (γ η) "(Hfacts & _ & Hx & Hw)".
    iEval (rewrite big_sepMS_singleton) in "Hx".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Corollary start_empty :
    heap_closed pool -> ⊢ |==> ∃ γ η, facts γ ∗ store γ η s ∅ None.
  Proof.
    iIntros (Hclosed). have Hlive : rooted pool ∅ by intros x; rewrite gmultiset_elem_of_empty.
    iMod (start_counted _ Hclosed Hlive) as (γ η) "(Hfacts & _ & _ & Hw)".
    iModIntro. iExists γ,η. by iFrame.
  Qed.
End Start.
